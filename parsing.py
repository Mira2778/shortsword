import logging
from lark import Lark, Transformer, Token, Tree
from lark.visitors import Interpreter, Discard, v_args
from itertools import product
from collections import defaultdict
from pathlib import Path
from operator import methodcaller, attrgetter

def head(iterable):
    for i in iterable: return i

sabre_problem_def = r"""
    _seq{x, sep}: x (sep x)*  # Define a sequence of x sep x sep x ...

    ?start: library_decl
    library_decl: fragment_decl*
    fragment_decl: "~" ext_expr "~" problem_decl
    ?ext_expr : ext_disj
    ?ext_disj : ext_conj ("or" ext_conj)*
    ?ext_conj : ext_nega ("and" ext_nega)*
    ?ext_nega : EXTNEGOP _ext_atom | _ext_atom
    _ext_atom : value | "(" ext_disj ")"
    EXTNEGOP : "not"

    problem_decl: declaration*
    declaration : (thing_decl | conjunction | utility_decl) ";"
    _decl_info : multitype_tag | eventbody | ("=" proposition)
    thing_decl : _decl_ops sym_name _decl_info?

    eventbody : "{" precondition_decl ";" effect_decl ";" [consenting ";"] [observing ";"] "}"
    ?precondition_decl: "precondition" ":" proposition
    ?effect_decl: "effect" ":" conjunction
    consenting: "consenting" ":" _seq{value, ","}?
    observing: "observing" paramslist ":" proposition
    
    utility_decl : "utility" "(" [value] ")" ":" proposition

    # describing expressions
    ?proposition : disjunction
    ?disjunction: conjunction ("|" conjunction)*
    ?conjunction: conditional ("&" conditional)*
    ?conditional: _if_op "(" proposition ")" expansion (_elseif_op "(" proposition ")" expansion)* (_else_op expansion)?
                | expansion
                | new_fluent multitype_tag
                | NEGATION_OP new_fluent multitype_tag
    ?expansion : "forall" paramslist expansion
              | existential
    ?existential : [NEGATION_OP] _quant_op paramslist comparison
               | comparison
    ?comparison : eff_sum (COMPARISON_OP eff_sum)?
               | new_fluent ASSIGN_OP eff_sum
               | NEGATION_OP new_fluent
               | NEGATION_OP "(" proposition ")"
               | "(" proposition ")"
               | _belief_op "(" sym_name "," comparison ")"
               | new_fluent ASSIGN_OP selector
    # math handling
    ?eff_sum : _arith_exp_op paramslist eff_sum
              | _if_op "(" proposition ")" _eff_atom _else_op eff_add
              | eff_add
    ?eff_add : _eff_atom (ARITHMETIC_OP eff_add)?
    _eff_atom : new_fluent | "(" eff_sum ")"

    ?new_fluent : sym_name
                | _belief_op "(" sym_name "," new_fluent ")"
    ?sym_name : value paramslist?
    paramslist : "(" _seq{param, ","}? ")"
    ?param :  CNAME singletype_tag
            | sym_name

    selector : "[" _seq{CNAME, ","} "]"
    singletype_tag : ":" CNAME
    multitype_tag : ":" _seq{CNAME, ","}
    value : CNAME | SIGNED_INT | UNKNOWN | SIGNED_FLOAT

    # describing plans
    plan_decl : (event_stmt | goal_decl)*
    event_stmt : CNAME "(" _seq{value, ","}? ")"
    goal_decl : "goal" "(" proposition ")"

    // Psudeo-terminals
    !_decl_ops : "type" | "entity" | "property" | "action" | "trigger" | "function" | "macro"
    !_if_op: "if"
    !_elseif_op: "elseif"
    _else_op: "else"
    !_quant_op: "forall"|"exists"
    !_arith_exp_op: "sum"|"product"
    !_belief_op: "believes"

    // Terminals
    %import common.SIGNED_INT
    %import common.SIGNED_FLOAT
    %import common.CNAME
    %import common.WS
    %import common.C_COMMENT
    %import common.CPP_COMMENT

    LOGICAL_OP : "&"|"|"
    COMPARISON_OP : "=="|"!="|">"|"<"|"<="|">="
    ARITHMETIC_OP : "+"|"-"|"*"|"/"
    NEGATION_OP : "!"
    ASSIGN_OP : "="
    UNKNOWN : "?"

    %ignore WS
    %ignore C_COMMENT
    %ignore CPP_COMMENT
"""

# represents numbers, booleans, unknown, and names for types/entities/actions/triggers/expressions
class SymValue:
    def __init__(self, value):
        if isinstance(value, SymValue): 
            value = value
        self.value = value
        self.priority = None
    def __str__(self):
        return '?' if self.value is None else str(self.value)
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymValue) and self.value == other.value
    def __hash__(self):
        return hash(str(self))
    def simplify(self):
        return self
    def prepend(self, value):
        if isinstance(self.value, str):
            return value + self.value
        raise TypeError(f'cannot prepend to {self.value} ({type(self.value)})')
    def apply(self, functor=lambda x: x):
        return functor(self)
    def apply_macros(self, macros):
        return self
    def resolve_selector(self, entities_by_type):
        return self
    def sub_params(self, replace):
        return replace.get(self, self)
    def ext_test(self, active):
        return self.value in active

# represents signatures and their definitions
class SymPredicate:
    def __init__(self, name, args):
        self.name = name
        self.args = args
        self.priority = None
    def __str__(self):
        return f'{self.name}({self.args})'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymPredicate) and self.name == other.name and self.args == other.args
    def __hash__(self):
        return hash((self.name, self.args))
    def simplify(self):
        return self
    def apply(self, functor=lambda x: x):
        return functor(self)
    def apply_macros(self, macros):
        if self.name in macros:
            return macros[self.name].using_args(self.args)
        else:
            return self
    def sub_params(self, replace):
        return SymPredicate(self.name, self.args.sub_params(replace))
    def prepend(self, string):
        return SymPredicate(self.name.prepend(string), self.args)
    def with_name(self, name):
        if isinstance(name, SymValue):
            return SymPredicate(name, self.args)
        else:
            return SymPredicate(SymValue(name), self.args)
    def params_to_args(self):
        return SymPredicate(self.name, SymSequence(*(a.symbol for a in self.args)))
    def resolve_selector(self, entities_by_type):
        return self

# represents lists of typenames/parameters/arguments/characters
class SymSequence:
    def __init__(self, *args):
        self.args = args
        self.priority = None
    def __str__(self):
        return f'{", ".join(map(str, self.args))}'
    def __repr__(self): return str(self)
    def __len__(self): return len(self.args)
    def __iter__(self): return iter(self.args)
    def __eq__(self, other):
        return isinstance(other, SymSequence) and self.args == other.args
    def __hash__(self):
        return hash(self.args)
    def simplify(self):
        return self
    def apply(self, functor=lambda x: x):
        return SymSequence(*map(methodcaller('apply', functor), self.args))
    def sub_params(self, replace):
        return SymSequence(*(replace.get(arg, arg) for arg in self.args))

# represents type checks and parameters
class SymTagged:
    def __init__(self, symbol, tag):
        self.symbol = symbol
        self.tag = tag
        self.priority = None
    def __str__(self):
        return f'{self.symbol} : {self.tag}'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymTagged) and self.symbol == other.symbol and self.tag == other.tag
    def __hash__(self):
        return hash((self.symbol, self.tag))
    def simplify(self):
        return self
    def ext_test(self, active):
        return self.symbol in active
    def apply(self, functor=lambda x: x):
        return SymTagged(functor(self.symbol), self.tag.apply(functor))
    def apply_macros(self, macros):
        if self.symbol in macros:
            raise NotImplementedError()
            return macros[self.symbol]
        return self
    def sub_params(self, replace):
        return self

# represents the body of actions/triggers
class SymDict:
    def __init__(self, data):
        self.data = data
        self.precondition = data.get('precondition', SymDisjunction())
        self.effect = data.get('effect', SymConjunction())
        self.consenting = data.get('consenting')
        self.observing = data.get('observing')
        self.priority = None
    def __str__(self):
        entries = []
        for key, value in self.data.items():
            entries.append(f'{key}: {value};')
        return f'{{{" ".join(entries)}}}'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymDict) and self.data == other.data
    def __hash__(self):
        return hash((self.precondition, self.effect, self.consenting, self.observing))
    def pretty_str(self, indent=''):
        entries = []
        for key, value in self.data.items():
            entries.append(f'\n{indent + "    "}{key}:\n{indent + "        "}{value};')
        if entries:
            return f'{{{"".join(entries)}\n{indent}}}'
        else:
            return '{}'
    def simplify(self):
        return SymDict({key: value.simplify() for key, value in self.data.items()})
    def apply(self, functor=lambda x: x):
        return SymDict({key: value.apply(functor) for key, value in self.data.items()})
    def apply_macros(self, macros):
        new_data = {}
        for key, value in self.data.items():
            if key in {'precondition', 'effect'}:
                new_data[key] = value.apply_macros(macros)
            else:
                new_data[key] = value
        return SymDict(new_data)
    def sub_params(self, replace):
        new_data = {}
        for key, value in self.data.items():
            new_data[key] = value.sub_params(replace)
        return SymDict(new_data)

# represents special selector assignments
class SymSelector:
    def __init__(self, options):
        self.options = options
        self.priority = None
    def __str__(self):
        return f'[{self.options}]'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymSelector) and self.options == other.options
    def __hash__(self):
        return hash(self.options)
    def simplify(self):
        return self
    def apply(self, functor=lambda x: x):
        return self.options.apply(functor)
    def resolve_selector(self, entities_by_type):
        selectable = []
        for typename in self.options.args:
            if typename.value in entities_by_type:
                selectable.append(entities_by_type[typename.value][0])
        selectable += entities_by_type['FIRST_LOC']
        return SymValue(selectable[0])

# represents conjunctions of extensions, logical expressions, or effect parts
class SymConjunction:
    def __init__(self, *args, nl_op=False):
        self.args = frozenset(args)
        self.nl_op = nl_op
        self.op_str = ' and ' if nl_op else ' & '
        self.priority = 1
    def __str__(self):
        return self.op_str.join(map(lambda a:
            f"{a}" if a.priority is None or self.priority <= a.priority else f"({a})" , self.args))
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymConjunction) and self.args == other.args
    def __hash__(self):
        return hash(self.args)
    def simplify(self):
        if len(self.args) == 1:
            return head(self.args).simplify()
        else:
            return SymConjunction(*map(methodcaller('simplify'), self.args), nl_op=self.nl_op)
    def apply(self, functor=lambda x: x):
        return SymConjunction(*map(methodcaller('apply', functor), self.args))
    def ext_test(self, active):
        return all(map(methodcaller('ext_test', active), self.args))
    def apply_macros(self, macros):
        return SymConjunction(*map(methodcaller('apply_macros', macros), self.args), nl_op=self.nl_op)
    def sub_params(self, replace):
        return SymConjunction(*map(methodcaller('sub_params', replace), self.args), nl_op=self.nl_op)

# represents disjunctions of extensions, selector options, or logical expressions
class SymDisjunction:
    def __init__(self, *args, nl_op=False):
        self.args = frozenset(args)
        self.op_str = ' or ' if nl_op else ' | '
        self.nl_op = nl_op
        self.priority = 0
    def __str__(self):
        # the following could be possible if Sabre were changed
        # return self.op_str.join(map(lambda a:
        #     f"{a}" if a.priority is None or self.priority <= a.priority else f"({a})" , self.args))
        return self.op_str.join(map(lambda a:
            f"{a}" if a.priority is None or self.priority <= a.priority and not isinstance(a, SymConjunction) else f"({a})" , self.args))
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymDisjunction) and self.args == other.args
    def __hash__(self):
        return hash(self.args)
    def simplify(self):
        if len(self.args) == 1:
            return head(self.args).simplify()
        else:
            return SymDisjunction(*map(methodcaller('simplify'), self.args), nl_op=self.nl_op)
    def apply(self, functor=lambda x: x):
        return SymDisjunction(*map(methodcaller('apply', functor), self.args))
    def ext_test(self, active):
        return any(map(methodcaller('ext_test', active), self.args))
    def apply_macros(self, macros):
        return SymDisjunction(*map(methodcaller('apply_macros', macros), self.args), nl_op=self.nl_op)
    def sub_params(self, replace):
        return SymDisjunction(*map(methodcaller('sub_params', replace), self.args), nl_op=self.nl_op)

# represents negations of extension expressions, logical expressions, boolean assignments
class SymNegation:
    def __init__(self, arg, nl_op=False):
        self.arg = arg
        self.op_str = 'not ' if nl_op else '!'
        self.nl_op = nl_op
        self.priority = 5
    def __str__(self):
        if not self.arg.priority is None and self.priority <= self.arg.priority:
            return f'{self.op_str}({self.arg})'
        return f'{self.op_str}{self.arg}'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymNegation) and self.arg == other.arg
    def __hash__(self):
        return hash(('not', self.arg))
    def simplify(self):
        return SymNegation(self.arg.simplify(), nl_op=self.nl_op)
    def apply(self, functor=lambda x: x):
        return SymNegation(self.arg.apply(functor), nl_op=self.nl_op)
    def ext_test(self, active):
        return not self.arg.ext_test(active)
    def apply_macros(self, macros):
        return SymNegation(self.arg.apply_macros(macros), nl_op=self.nl_op)
    def sub_params(self, replace):
        return SymNegation(self.arg.sub_params(replace), nl_op=self.nl_op)

# represents believes operator
class SymOperator:
    def __init__(self, op, name, args):
        self.op = op
        self.name = name
        self.args = args
        self.priority = None
    def __str__(self):
        return f'{self.op}({self.name}, {self.args})'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymOperator) and self.op == other.op and self.name == other.name and self.args == other.args
    def __hash__(self):
        return hash((self.op, self.name, self.args))
    def simplify(self):
        return SymOperator(self.op, self.name, self.args.simplify())
    def apply(self, functor=lambda x: x):
        return SymOperator(self.op, self.name, self.args.apply(functor))
    def apply_macros(self, macros):
        return SymOperator(self.op, self.name, self.args)
    def sub_params(self, replace):
        return SymOperator(self.op, self.name, self.args.sub_params(replace))

# represents forall, exists, sum, and product
class SymQuantifier:
    def __init__(self, op, paramlist, expression):
        self.op = op
        self.paramlist = paramlist
        self.symbol = SymPredicate(SymValue(op), paramlist)
        self.expression = expression
        self.priority = 3
    def __str__(self):
        if self.expression.priority is None or self.priority > self.expression.priority:
            return f'{self.op}({self.paramlist}) ({self.expression})'
        return f'{self.op}({self.paramlist}) {self.expression}'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymQuantifier) and self.op == other.op and self.paramlist == other.paramlist and self.expression == other.expression
    def __hash__(self):
        return hash((self.op, self.paramlist, self.expression))
    def simplify(self):
        return SymQuantifier(self.op, self.paramlist, self.expression.simplify())
    def apply(self, functor=lambda x: x):
        return SymQuantifier(self.op, self.paramlist.apply(functor), self.expression.apply(functor))
    def apply_macros(self, macros):
        return SymQuantifier(self.op, self.paramlist, self.expression.apply_macros(macros))
    def sub_params(self, replace):
        return SymQuantifier(self.op, self.paramlist, self.expression.sub_params(replace))
    def resolve_selector(self, entities_by_type):
        return SymQuantifier(self.op, self.paramlist, self.expression.resolve_selector(entities_by_type))

# represents if/elseif/else
class SymConditional:
    def __init__(self, antecedent, consequent, default=None):
        self.antecedent = antecedent
        self.consequent = consequent
        self.default = default
        self.priority = 2
    def __str__(self):
        cons_wrap = str(self.consequent)
        if not (self.consequent.priority is None or self.priority <= self.consequent.priority):
            cons_wrap = f'({cons_wrap})'
        if self.default is None: return f'if ({self.antecedent}) {cons_wrap}'
        def_wrap = str(self.default)
        if not (self.default.priority is None or self.priority < self.default.priority):
            def_wrap = f'({def_wrap})'
        return f'if ({self.antecedent}) {cons_wrap} else {def_wrap}'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymConditional) and self.antecedent == other.antecedent and self.consequent == other.consequent and self.default == other.default
    def __hash__(self):
        return hash((self.antecedent, self.consequent, self.default))
    def simplify(self):
        return SymConditional(self.antecedent.simplify(), self.consequent.simplify(),
            None if self.default is None else self.default.simplify())
    def apply(self, functor=lambda x: x):
        return SymConditional(self.antecedent.apply(functor), self.consequent.apply(functor), 
            None if self.default is None else self.default.apply(functor))
    def apply_macros(self, macros):
        return SymConditional(self.antecedent.apply_macros(macros), self.consequent.apply_macros(macros), 
            None if self.default is None else self.default.apply_macros(macros))
    def sub_params(self, replace):
        return SymConditional(self.antecedent.sub_params(replace), self.consequent.sub_params(replace), 
            None if self.default is None else self.default.sub_params(replace))

# represents + - * / == != > < <= >= and =
class SymRelation:
    def __init__(self, lhs, op, rhs):
        self.lhs = lhs
        self.op = op
        self.rhs = rhs
        if self.op == '=':
            self.priority = 8
        elif self.op in {'+', '-', '*', '/'}:
            self.priority = 7
        elif self.op in {'>', '<', '<=', '>=', '==', '!='}:
            self.priority = 6
    def __str__(self):
        rhs_wrap = f'{self.rhs}'
        if not self.rhs.priority is None and self.rhs.priority < self.priority:
            rhs_wrap = f'({rhs_wrap})'
        lhs_wrap = f'{self.lhs}'
        if self.op != '=' and not self.lhs.priority is None and self.lhs.priority < self.priority:
            lhs_wrap = f'({lhs_wrap})'
        return f'{lhs_wrap} {self.op} {rhs_wrap}'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymRelation) and self.op == other.op and self.lhs == other.lhs and self.rhs == other.rhs
    def __hash__(self):
        return hash((self.op, self.lhs, self.rhs))
    def simplify(self):
        return SymRelation(self.lhs.simplify(), self.op, self.rhs.simplify())
    def apply(self, functor=lambda x: x):
        return SymRelation(self.lhs.apply(functor), self.op, self.rhs.apply(functor))
    def apply_macros(self, macros):
        return SymRelation(self.lhs.apply_macros(macros), self.op, self.rhs.apply_macros(macros))
    def sub_params(self, replace):
        return SymRelation(self.lhs.sub_params(replace), self.op, self.rhs.sub_params(replace))
    def resolve_selector(self, entities_by_type):
        return SymRelation(self.lhs.resolve_selector(entities_by_type), self.op, self.rhs.resolve_selector(entities_by_type))

# represents type, entity, property, action, trigger, function, macro, and utility definitions (decl_type stores which)
# symbol holds the typename, entity name, or the property/action/trigger/utility signature
# attachment is an expression for initial/macro/function/utility, a set of types for type/entity/property, a dict for action/trigger
class SymDecl:
    def __init__(self, decl_type, symbol, attachment=None):
        self.decl_type = str(decl_type)
        self.symbol = symbol
        self.attachment = attachment
        self.priority = None
    def __str__(self):
        if self.attachment is None:
            return f'{self.decl_type} {self.symbol}'
        elif self.decl_type == 'initial':
            return f'{self.attachment}'
        elif self.decl_type == 'utility':
            return f'{self.symbol}: {self.attachment}'
        if isinstance(self.attachment, SymSequence):
            sep = ' : '
        elif self.decl_type in {'macro', 'function'}:
            sep = ' = '
        else:
            sep = ' '
        return f'{self.decl_type} {self.symbol}{sep}{self.attachment}'
    def __repr__(self): return str(self)
    def __eq__(self, other):
        return isinstance(other, SymDecl) and self.decl_type == other.decl_type and self.symbol == other.symbol and self.attachment == other.attachment
    def __hash__(self):
        return hash((self.decl_type, self.symbol, self.attachment))
    def pretty_str(self, indent='', pp=None):
        if self.decl_type in {'action', 'trigger'}:
            return f'{indent}{self.decl_type} {self.symbol} {self.attachment.pretty_str(indent)}'
        else:
            return f'{indent}{self}'
    def simplify(self):
        if self.attachment is None:
            return self
        else:
            return SymDecl(self.decl_type, self.symbol, self.attachment.simplify())
    def as_macro(self):
        if self.decl_type == 'function': return SymDecl('macro', self.symbol.params_to_args(), self.attachment)
    def as_derived_pair(self, args=None):
        if self.decl_type == 'function':
            property_decl = SymDecl('property', self.symbol, SymSequence(SymValue('number')))
            trigger_decl = SymDecl('trigger',  self.symbol.prepend('set_'), SymDict({
                'precondition': SymRelation(self.symbol.params_to_args(),'!=', self.attachment),
                      'effect': SymRelation(self.symbol.params_to_args(),'=' , self.attachment),}))
            if args is None:
                return property_decl, trigger_decl
            else:
                return property_decl.using_args(args), trigger_decl.using_args(args)
    def apply(self, functor=lambda x: x):
        return SymDecl(self.decl_type, None if self.symbol is None else self.symbol.apply(functor),
            None if self.attachment is None else self.attachment.apply(functor))
    def apply_macros(self, macros):
        if self.decl_type in {'action', 'trigger', 'utility'}:
            return SymDecl(self.decl_type, self.symbol, self.attachment.apply_macros(macros))
        else:
            return self
    def resolve_selector(self, entities_by_type):
        if self.decl_type in {'initial'}:
            return SymDecl(self.decl_type, self.symbol, self.attachment.resolve_selector(entities_by_type))
        else:
            return self
    def using_args(self, args):
        if len(self.symbol.args) != len(args): raise RuntimeError(f'{self.symbol.args} and {args} differ in length')
        if self.decl_type == 'property':
            replacements = {param: sub for param, sub in zip(self.symbol.args, args)}
            return SymDecl(self.decl_type, self.symbol.sub_params(replacements), self.attachment.sub_params(replacements))
        elif self.decl_type == 'trigger':
            replacements = {param: sub for param, sub in zip(self.symbol.args, args)}
            replacements.update({param.symbol: sub for param, sub in zip(self.symbol.args, args)})
            return SymDecl(self.decl_type, self.symbol.sub_params(replacements), self.attachment.sub_params(replacements))
        elif self.decl_type == 'macro':
            replacements = {param: sub for param, sub in zip(self.symbol.args, args)}
            return self.attachment.sub_params(replacements)
        raise NotImplementedError(f'not implemented for {self.decl_type}')

class SymLibrary:
    def __init__(self, fragments):
        self.fragments = fragments
    def __str__(self):
        return f'SymLibrary with {len(self.fragments)} fragments'
    def __repr__(self): return str(self)
    def ext_test(self, active):
        selected = []
        for fragment in self.fragments:
            if fragment.expression.ext_test(active):
                selected += fragment.subproblem.args
        return SymProblem(selected)

class SymFragment:
    def __init__(self, expression, subproblem):
        self.expression = expression
        self.subproblem = subproblem
    def __str__(self):
        return f'SymFragment for {self.expression} with {len(self.subproblem.args)} declarations'
    def __repr__(self): return str(self)

class SymProblem:
    def __init__(self, args):
        self.args = args
        self.name = None
        self.header_lines = None
    def __str__(self):
        return f'SymProblem with {len(self.args)} declarations'
    def __repr__(self): return str(self)
    def pretty_str(self, indent=''):
        entries = []
        if not self.header_lines is None:
            for line in self.header_lines:
                entries.append('// ' + line)
        for arg in self.args:
            entries.append(f'{arg.pretty_str(indent)};')
        return '\n'.join(entries)
    def add_name(self, name):
        self.name = name
    def add_header(self, header_lines):
        self.header_lines = header_lines
    def process_macros(self):
        macros = {}
        others = []
        for declaration in self.args:
            if declaration.decl_type == 'macro':
                macros[declaration.symbol.name] = declaration
            else:
                others.append(declaration)
        return SymProblem([declaration.apply_macros(macros).simplify() for declaration in others])
    def add_entities(self, entries, first_location):
        entities_by_type = defaultdict(list)
        for name, typename in entries:
            entities_by_type[typename].append(name)
            self.args.append(SymDecl('entity', SymValue(name), SymSequence(SymValue(typename))))
        entities_by_type['FIRST_LOC'] = first_location
        for i in range(len(self.args)):
            declaration = self.args[i]
            if declaration.decl_type == 'initial':
                self.args[i] = declaration.resolve_selector(entities_by_type)
    def add_initials(self, initial_state):
        for (name, *args), value in initial_state.items():
            symbol = SymPredicate(SymValue(name), SymSequence(*map(SymValue, args)))
            self.args.append(SymDecl('initial', None, SymRelation(symbol, '=', SymValue(value))))
    def add_utilities(self, utilities, using_undead=False, limit_derived=True):
        all_symbols = set()
        processed = []
        for who, entries in utilities.items():
            util_symbol = SymPredicate(SymValue('utility'), SymSequence() if who == 'STORY' else SymSequence(SymValue(who)))
            parts = []
            for name, *args in entries:
                symbol = SymPredicate(SymValue(name), SymSequence(*map(SymValue, args)))
                if SymValue(None) in symbol.args:
                    parts.append(SymPredicate(SymValue(name + '_unk'), SymSequence(*filter(lambda a: a != SymValue(None), map(SymValue, args)))))
                else:
                    parts.append(symbol)
            processed.append((util_symbol, parts))
            all_symbols |= set(parts)
            if who != 'STORY' and using_undead:
                all_symbols.add(SymPredicate(SymValue('avenged'), SymSequence(SymValue(who))))
        part_names = {goal_symbol.name for goal_symbol in all_symbols}
        functions = [declaration for declaration in self.args
            if declaration.decl_type == 'function' and declaration.symbol.name in part_names]
        derived_properties = []
        if not limit_derived:
            for declaration in functions:
                property_decl, trigger_decl = declaration.as_derived_pair()
                derived_properties.extend((property_decl, trigger_decl))
        else:
            for goal_symbol in all_symbols:
                matching = [d for d in functions if goal_symbol.name == d.symbol.name]
                if len(matching) != 1: raise RuntimeError(f'{matching} for {goal_symbol}')
                property_decl, trigger_decl = matching[0].as_derived_pair(goal_symbol.args)
                derived_properties.extend((property_decl, trigger_decl))
        self.args.extend(derived_properties)
        for util_symbol, util_items in processed:
            while len(util_items) > 1:
                end = util_items.pop()
                util_items[-1] = SymRelation(util_items[-1], '+', end)
            if len(util_items):
                self.args.append(SymDecl('utility', util_symbol, util_items[-1]))
    def simplify(self, util_macros=False):
        decls = [declaration.simplify() for declaration in self.args if declaration.decl_type != 'function']
        order = { 'type': 0, 'entity': 1, 'property': 2,
            'initial': 3, 'action': 4, 'trigger': 5, 'utility': 6 }
        decls.sort(key=lambda d: order[d.decl_type])
        if util_macros:
            part_decls = [declaration.as_macro() for declaration in self.args if declaration.decl_type == 'function']
            sym_problem = SymProblem(decls + part_decls).process_macros().simplify(util_macros=False)
        else:
            sym_problem = SymProblem(decls)
        # strings = set()
        # for arg in sym_problem.args:
        #     arg.apply(lambda x: strings.add((str(x), type(x))))
        # for name, typename in strings:
        #     print(name, typename)
        return sym_problem
    def remove_actions(self, actions):
        to_remove = []
        for i, arg in enumerate(self.args):
            if arg.decl_type == 'action' and str(arg.symbol.name) in actions:
                to_remove.append(i)
        for i in reversed(to_remove):
            del self.args[i]

class TreeToSymbolic(Transformer):
    def library_decl(self, tokens):
        return SymLibrary(tokens)
    @v_args(inline=True)
    def fragment_decl(self, exts, frag):
        return SymFragment(exts, frag)
    def problem_decl(self, tokens):
        return SymProblem(tokens)
    def ext_disj(self, tokens):
        return SymDisjunction(*tokens, nl_op=True)
    def disjunction(self, tokens):
        return SymDisjunction(*tokens)
    def ext_conj(self, tokens):
        return SymConjunction(*tokens, nl_op=True)
    def conjunction(self, tokens):
        return SymConjunction(*tokens)
    def ext_nega(self, tokens):
        if len(tokens) > 1:
            return SymNegation(tokens[-1], nl_op=True)
        # no else because of ?
    @v_args(inline=True)
    def declaration(self, thing):
        if isinstance(thing, SymDecl):
            return thing
        else:
            return SymDecl('initial', None, thing)
    def thing_decl(self, tokens):
        extra_data = tokens[-1] if len(tokens) == 3 else None
        if 2 <= len(tokens) <= 3:
            return SymDecl(str(tokens[0]), tokens[1], extra_data)
        else:
            raise RuntimeError(f'{tokens!r} has the wrong number of tokens')
    @v_args(inline=True)
    def utility_decl(self, perspective, expression):
        return SymDecl('utility', SymPredicate(SymValue('utility'), SymSequence() if perspective is None else SymSequence(perspective)), expression)
    @v_args(inline=True)
    def eventbody(self, pre, eff, con=None, obs=None):
        body = {'precondition': pre, 'effect': eff}
        if not con is None:
            body['consenting'] = con
        if not obs is None:
            body['observing'] = obs
        return SymDict(body)
    @v_args(inline=True)
    def observing(self, paramlist, proposition):
        return SymQuantifier('observing', paramlist, proposition)
    def conditional(self, tokens):
        if isinstance(tokens[0], Token) and tokens[0].type == 'IF':
            parts = [tokens[1:3]]
            end = 3
            if len(tokens) > end and isinstance(tokens[end], Token) and tokens[end].type == 'ELSEIF':
                parts.append(tokens[4:6])
                end = 6
            else:
                return SymConditional(*tokens[1:])
            if len(tokens) > end and isinstance(tokens[end], Token) and tokens[end].type == 'ELSEIF':
                raise NotImplementedError()
            else:
                return SymConditional(*tokens[1:3], SymConditional(*tokens[4:]))
        elif isinstance(tokens[0], Token) and tokens[0].type == 'NEGATION_OP':
            return SymNegation(SymTagged(tokens[1], tokens[2]))
        elif len(tokens) == 2:
            return SymTagged(tokens[0], tokens[1])
        # no else because of ?
    @v_args(inline=True)
    def expansion(self, paramlist, rhs):
        return SymQuantifier('forall', paramlist, rhs)
    @v_args(inline=True)
    def existential(self, negation, op, paramlist, rhs):
        quantifier = SymQuantifier(str(op), paramlist, rhs)
        return quantifier if negation is None else SymNegation(quantifier)
    def comparison(self, tokens):
        if isinstance(tokens[0], Token) and tokens[0].type == 'NEGATION_OP':
            return SymNegation(tokens[1])
        elif isinstance(tokens[0], Token) and tokens[0].type == 'BELIEVES': # negation/relation/operator/pred etc
            return SymOperator(SymValue('believes'), tokens[1], *tokens[2:])
        elif isinstance(tokens[1], Token) and (tokens[1].type == 'ASSIGN_OP' or tokens[1].type == 'COMPARISON_OP'):
            return SymRelation(tokens[0], str(tokens[1]), tokens[2])
        else:
            raise NotImplementedError(f'comparison with ({", ".join(map(str, tokens))})')
    @v_args(inline=True)
    def eff_add(self, lhs, op, rhs):
        return SymRelation(lhs, str(op), rhs)
    def eff_sum(self, tokens):
        if isinstance(tokens[0], Token) and tokens[0].type in {'SUM', 'PRODUCT'}:
            op, paramlist, rhs = tokens
            return SymQuantifier(str(op), paramlist, rhs)
        elif len(tokens) > 1:
            return SymConditional(*tokens[1:])
        # no else because of ?
    def new_fluent(self, tokens):
        if len(tokens) > 1 and tokens[0].type == 'BELIEVES':
            return SymOperator(SymValue('believes'), tokens[1], *tokens[2:])
        # no else because of ?
    def sym_name(self, tokens):
        if len(tokens) > 1:
            return SymPredicate(*tokens)
        # no else because of ?
    def param(self, tokens):
        if len(tokens) > 1:
            return SymTagged(SymValue(str(tokens[0])), tokens[1])
        # no else because of ?
    def selector(self, tokens):
        return SymSelector(SymSequence(*map(SymValue, tokens)))
    @v_args(inline=True)
    def singletype_tag(self, name):
        return SymSequence(SymValue(name))
    def multitype_tag(self, tokens):
        return SymSequence(*map(SymValue, tokens))
    def paramslist(self, tokens):
        return SymSequence(*tokens)
    def consenting(self, tokens):
        return SymSequence(*tokens)
    @v_args(inline=True)
    def value(self, name):
        if isinstance(name, Token) and name.type == 'SIGNED_INT':
            return SymValue(int(name))
        elif isinstance(name, Token) and name.type == 'CNAME':
            return SymValue(str(name))
        elif isinstance(name, Token) and name.type == 'UNKNOWN':
            return SymValue(None)
        else:
            raise RuntimeError(f'{name!r} is not a valid token type')
    def SIGNED_INT(self, token):
        return token.update(value=int(token))

class MTSParser:
    def __init__(self):
        self.problem_parser = Lark(sabre_problem_def, parser='lalr', start=['library_decl','problem_decl', 'plan_decl', 'proposition'])
    def parse_library_file(self, file_path):
        problem_name = file_path.stem
        logging.info(f'parsing {problem_name} at {file_path}')
        with file_path.open() as fp:
            tree = self.problem_parser.parse(fp.read(), start='library_decl')
            sym_library = TreeToSymbolic().transform(tree)
            return sym_library
    def parse_problem_file(self, file_path):
        problem_name = file_path.stem
        logging.info(f'parsing {problem_name} at {file_path}')
        with file_path.open() as fp:
            tree = self.problem_parser.parse(fp.read(), start='problem_decl')
            sym_problem = TreeToSymbolic().transform(tree)
            return sym_problem
    def parse_proposition(self, problem, string):
        tree = self.problem_parser.parse(string, start='proposition')
        tree = ApplyUniverse(problem.universe).transform(tree)
        return TreeToLogic(problem).transform(tree)
    def parse_plan_file(self, problem, file_path):
        with file_path.open() as fp:
            tree = self.problem_parser.parse(fp.read(), start='plan_decl')
            tree = ApplyUniverse(problem.universe).transform(tree)
            plan, goal = TreeToLogic(problem).transform(tree)
        return plan, goal

mts_parser = MTSParser()
