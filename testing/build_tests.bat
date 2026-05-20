set py_file=./MTtoS.py
set in_dir=./mt_files/
set out_dir=./output/
set extra=
REM e.g. set extra=--ext_spec data/ext_spec.txt
python %py_file% %in_dir%minimal_test.yaml --out_dir ./output/ %extra%
python %py_file% %in_dir%maximal_test.yaml --out_dir ./output/ %extra%
python %py_file% %in_dir% --pattern test_*.yaml --out_dir ./output/ %extra%
python %py_file% %in_dir%test_commerce.yaml --out_dir %out_dir% --remove give %extra%
python %py_file% %in_dir%test_forgiveness.yaml --out_dir %out_dir% --remove jailbreak %extra%
python %py_file% %in_dir%test_healing.yaml --out_dir %out_dir% --remove recover %extra%
python %py_file% %in_dir%test_painfree.yaml --out_dir %out_dir% --remove recover %extra%
python %py_file% %in_dir%test_undead.yaml --out_dir %out_dir% --remove rise %extra%
