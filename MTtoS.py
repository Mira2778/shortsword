import logging
import errno, os # for errno, strerror
import sys # for stderr, stdout
from argparse import ArgumentParser
from pathlib import Path
import yaml
from parsing import mts_parser

# TODO
#   standalone parser version (python -m lark.tools.standalone .\mt_sabre.lark --out .\mt_sabre_parser.py)
#   some way to control utility scaling
#   also need to think on whether story goals should be handled differently from character
#   and maybe adjustments to balance utilities
#   various clean-up things
#       logging
#       command line argument help
#       versioning...?
#       inline documentation, at least

def process_microtales_file(mt_lib, file_path):
    with file_path.open() as fp:
        definition = yaml.safe_load(fp)
    if 'name' not in definition: definition['name'] = file_path.stem
    problem_name = definition['name']
    extensions = {'Base'} | set(definition.get('extensions', []))
    locations = []
    for data in definition['locations']:
        locations += [(name, typename) for name, typename in data.items()]
    characters = []
    try:
        if definition.get('version', 1.1) > 1.0:
            for data in definition['characters']:
                characters += [(name, typename) for name, typename in data.items()]
        else:
            for name, typename in definition['characters'].items():
                characters.append((name, typename))
    except AttributeError:
        characters = []
        if definition.get('version', 1.1) > 1.0:
            for name, typename in definition['characters'].items():
                characters.append((name, typename))
        else:
            for data in definition['characters']:
                characters += [(name, typename) for name, typename in data.items()]
    initial_state = {}
    for start, end in definition.get('paths', []):
        initial_state[('path', start, end)] = True
        initial_state[('path', end, start)] = True
    for entry in definition.get('initial', []):
        initial_state[tuple(entry[:-1])] = entry[-1]
    utilities = {name: set() for name in ['STORY'] + list(map(lambda c: c[0], characters))}
    for entry in definition.get('goals', []):
        who = entry[0] if entry[0] in utilities else 'STORY'
        utilities[who].add(tuple(entry[0 if who == 'STORY' else 1:]))
    if {'Sickness', 'Violence'} & extensions:
        for who, _ in characters:
            utilities[who].add(('painfree', who))
    header = [f'{problem_name} MicroTales problem (generated from {file_path.name})',
        f'Extensions: {", ".join(map(str, extensions - {"Base"}))}']
    mt_problem = mt_lib.ext_test(extensions).process_macros()
    mt_problem.add_entities(locations + characters, locations[0])
    mt_problem.add_initials(initial_state)
    mt_problem.add_utilities(utilities, using_undead='Undead' in extensions)
    mt_problem = mt_problem.simplify()
    mt_problem.add_name(problem_name)
    mt_problem.add_header(header)
    return mt_problem

if __name__ == '__main__':
    def name_to_map(name, stem):
        return {'name': name, '_name': name.replace(' ', '_'),
            'lname': name.lower(), 'l_name': name.lower().replace(' ', '_'),
            'uname': name.upper(), 'u_name': name.upper().replace(' ', '_'),
            'stem': stem, '_stem': stem.replace(' ', '_'),
            'lstem': stem.lower(), 'l_stem': stem.lower().replace(' ', '_'),
            'ustem': stem.upper(), 'u_stem': stem.upper().replace(' ', '_'),
        }
    def main(args):
        logging.info('Program started.')
        mt_lib = mts_parser.parse_library_file(args.ext_spec)
        if not args.source.exists():
            raise OSError(errno.ENOENT, os.strerror(errno.ENOENT), str(args.source))
        if args.out_dir is None:
            args.out_dir = args.source if args.source.is_dir() else args.source.parents[0]
        elif not args.out_dir.exists():
            args.out_dir.mkdir()
        elif not args.out_dir.is_dir():
            raise OSError(errno.ENOTDIR, os.strerror(errno.ENOTDIR), str(args.out_dir))
        paths = args.source.glob(args.pattern) if args.source.is_dir() else [args.source]
        for subpath in paths:
            problem = process_microtales_file(mt_lib, subpath)
            if args.remove: problem.remove_actions(args.remove)
            target_name = args.name_template.format_map(name_to_map(problem.name, str(subpath.stem)))
            with (args.out_dir / target_name).open('w') as fp:
                print(problem.pretty_str(), file=fp)
            logging.info(f'Wrote file to {args.out_dir / target_name}.')
        logging.info('Program completed.')
        return 0
    parser = ArgumentParser(
                        prog='MicroTalesToSabre',
                        description='A program which constructs Sabre problems from MicroTales problem definitions.')
    parser.add_argument('source', type=Path, help='A YAML file containing the problem description to use, or a directory of the same.')
    parser.add_argument('--pattern', type=str, default='*.yaml', help='The glob-style pattern that should be used to select files from a directory.')
    parser.add_argument('--ext_spec', type=Path, default=(Path(__file__).parent.resolve() / 'data/ext_spec.txt'),
        help='The file containing the MicroTales extension specification to use.')
    parser.add_argument('--remove', nargs='+', default=[], help='Actions to remove from generated problems.')
    parser.add_argument('-O', '--out_dir', type=Path, help='A directory to output generated problems to.')
    parser.add_argument('--name_template', type=str, default='mts_{stem}.txt', help="""The template to use for naming output files.
         Certain arguments in curly braces will be subsituted with a version of the problem name. Valid forms match: "[l|u][_][name|stem]".
         The default template names files as "mts_{stem}.txt" where {stem} resolves to the original filename without its extension.""")
    parser.add_argument('-l', '--loglevel', metavar='LEVEL', choices=['DEBUG', 'INFO', 'WARNING', 'ERROR', 'CRITICAL'], default='WARNING', type=str.upper
        , help='The logging severity, selected from DEBUG, INFO, WARNING, ERROR, or CRITICAL.')
    parser.add_argument('-L', '--log', default='stderr', type=str.lower, help='The name of the file or stream to log to.')

    args = parser.parse_args()

    if args.log in {'stderr', '-', 'stdout'}:
        kwargs = {'stream': sys.stderr if args.log == 'stderr' else sys.stdout}
    else:
        kwargs = {'filename': args.log}
    logging.basicConfig(
        format='[%(asctime)s] (%(levelname)s|%(name)s|%(funcName)s) %(message)s', datefmt='%H:%M:%S',
        level=getattr(logging, args.loglevel.upper()), **kwargs)

    result = main(args)
    exit(result)
