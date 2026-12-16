set -euo pipefail
cd .checks/final4k
ulimit -c 0
f=lieb_master_reduction_export.ndjson
until [ -s "$f" ]; do
  if [ -s export.log ] || [ -s driver.log ]; then exit 1; fi
  sleep 4
done
until [ -s export.sha256 ]; do sleep 1; done
head -1 export.sha256 | sha256sum -c -
run_check() {
  local tool=$1
  shift
  local rc=0
  date -u +%FT%TZ > "$tool.start"
  "$@" > "${tool}_report.txt" 2>&1 || rc=$?
  date -u +%FT%TZ > "$tool.end"
  echo "$rc" > "$tool.exit"
  return "$rc"
}
run_check leanchecker leanchecker --from-export "$f" &
k2=$!
run_check leanchecker_paranoid leanchecker-paranoid --from-export "$f" &
k3=$!
(ulimit -s 16384; export RUST_MIN_STACK=16777216; run_check nanoda nanoda_bin nanoda.json < "$f") &
k4=$!
wait "$k2" "$k3" "$k4"
