#!/bin/bash
set -u
export PATH="/root/.elan/bin:/tools/node/bin:/usr/local/bin:/usr/bin:/bin"
export CODEX_HOME="/root/.codex_muze"
source /root/.codex_muze/muze.env
cd "/root/lean4_work/LiebMasterReductionLean"
/tools/node/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort="high" \
  -c service_tier="default" \
  --dangerously-bypass-approvals-and-sandbox \
  --skip-git-repo-check \
  -C "/root/lean4_work/LiebMasterReductionLean" \
  -o "/root/lean4_work/LiebMasterReductionLean/_muze_astra_high_r2_last.md" \
  - < "/root/lean4_work/LiebMasterReductionLean/_muze_astra_high_r2_prompt.md" > "/root/lean4_work/LiebMasterReductionLean/_muze_astra_high_r2_stdout.log" 2> "/root/lean4_work/LiebMasterReductionLean/_muze_astra_high_r2_stderr.log"
RC=$?
echo "EXIT_R2=$RC $(date -u +%Y-%m-%dT%H:%M:%SZ)" > "/root/lean4_work/LiebMasterReductionLean/_MUZE_ASTRA_HIGH_R2_DONE"
exit $RC
