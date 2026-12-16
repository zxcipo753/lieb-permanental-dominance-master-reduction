set -euo pipefail
cd .checks/final4k
f=lieb_master_reduction_export.ndjson
mapfile -t names < selected.txt
leanexport LiebMasterReductionLean -- "${names[@]}" > "$f.tmp" 2> export.log
test ! -s export.log
mv "$f.tmp" "$f"
sha256sum "$f" > export.sha256
pigz -n -p 3 -c "$f" > "$f.gz.tmp"
mv "$f.gz.tmp" "$f.gz"
sha256sum "$f.gz" >> export.sha256
pigz -dc "$f.gz" | cmp - "$f"
echo VERIFIED > gzip.status
