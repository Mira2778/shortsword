set py_file=./MTtoS.py
set in_dir=./mt_files/
set out_dir=./output/
set extra=
REM e.g. set extra=--ext_spec data/ext_spec.txt
python %py_file% %in_dir% --pattern *_example.yaml --out_dir ./output/ %extra%
python %py_file% %in_dir%bribery_example.yaml --out_dir %out_dir% --remove arrest %extra%
python %py_file% %in_dir%hamlet_example.yaml --out_dir %out_dir% --remove arrest %extra%
python %py_file% %in_dir%gramma_example.yaml --out_dir %out_dir% --remove arrest %extra%
