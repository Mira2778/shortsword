set sabre_jar_path=./testing/sabre.jar
REM Sabre is not included in this repository, the above is an example location
set in_dir=./output/
java -jar %sabre_jar_path% -p %in_dir%mts_test_arrest.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_commerce.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_drop.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_forgiveness.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_healing.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_marriage.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_painfree.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_teleport.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_trade.txt
java -jar %sabre_jar_path% -p %in_dir%mts_test_undead.txt