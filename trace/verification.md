# Redacted reconstructed verification record

This is a reconstructed record of the mathematical development and actual GitHub Actions verification, not a complete raw ChatGPT session export. Public commit history and CI logs preserve code changes, commands and compiler outputs. No private chat content or credentials are included.

AI: ChatGPT (GPT-6.2). Other tools: Python, NumPy, SymPy, Lean 4.35.0, pinned Mathlib and GitHub Actions. The proof is an independent development from the supplied registered PC-870 task.

- Initial complete set of proof modules: https://github.com/youn34756-ship-it/PC-000870/commit/d6542fd834653f7cf68e37bcbfa7205d02147d27 (2026-12-09 19:38:45 UTC).
- Actual public commits and CI runs: https://github.com/youn34756-ship-it/PC-000870/commits/main/ and https://github.com/youn34756-ship-it/PC-000870/actions.
- Actual key commands: lake build; lake env lean Solution.lean; lake comparator --config=comparator.json.
- Run 48508855972: all ten proof modules compiled, and the registered theorem's printed axioms were [propext, Classical.choice, Quot.sound].
- Run 48509543235: standalone compilation passed, but the comparator rejected a mismatching elaborated constant, PC000870.wernerHolevoChoi.
- Fix: move the unchanged registered model definitions to the beginning of the standalone source, matching the challenge elaboration context. The exact statement and definition bodies were retained. See commit ff4f8ecb3b7038314c5a72076aa6885da510b783 and run 48515109118.

See ../log.md for the sequence of earlier compiler diagnostics and their fixes. The original benchmark archive is not redistributed. Independent competitor #440 was found only during the final submission check; the initial proof-module commit predates that issue. No claim of priority over the competing analytic result is made.

## Final independent verification (2026-12-10)

[Run 48515109118](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48515109118) succeeded in all three stages: full module build, standalone submission build, and the registered Lean comparator replay. The actual comparator printed `Lean default kernel accepts the solution` and `Your solution is okay!`. The registered theorem depends only on propext, Classical.choice and Quot.sound. The tested submission file and current submission file have identical blob SHA fceabdb8db0c0b13596a0401f3a7d73d2343e705. See [check_output.txt](../check_output.txt) for the actual transcript (independent replay, not the original Python wrapper) and the derived score summary. The official Python-wrapper verdict remains pending.

## Strongest version: completed independent dual-theorem replay

[Run 48519342713](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48519342713) passed the complete twelve-module build, standalone build and comparator for both wernerHolevo_work_lower_bound and wernerHolevo_sharp_work_ratio. The actual kernel printed "Lean default kernel accepts the solution" and "Your solution is okay!". Both theorem axiom lists contain only propext, Classical.choice, Quot.sound. The exact independently checked blob 67b1226aad2a5f5b1c91d0f97ce0e8cf677193cd was promoted to submission/Solution.lean at commit 866f1b5436b7486899add899e25614b842d2d2dd. The original official registered theorem is unchanged; the extra strongest theorem and c=1 corollary are included. The original official Python wrapper remains a separate check; no official JSON is asserted. See check_output.txt for actual transcripts.
