# PC-870 — Werner–Holevo net-work bound

**Registered theorem and stronger quantitative theorem proved.** For the exact-information-battery model in PC-870, a universal constant c=1/16 suffices: whenever the full diamond error is at most 1/(16 d^4), with d=3^n and n>=1, the final-to-initial support-rank ratio s/r is at least d/2.

## Stronger quantitative result

For every allowed full diamond error epsilon, the independently checked theorem wernerHolevo_sharp_work_ratio establishes

    s/r >= d [1 - (4^(n+1)+5^n-1) epsilon/2].

In particular s/r >= d/2 for epsilon <= 1/(4^(n+1)+5^n-1), asymptotically of order d^(-log_3 5). The c=1 corollary of the registered statement is also formally proved. This is a sufficient window, not an optimality claim. Compared with the window 1/(8*25^n) in independent issue #440, the new window is larger (for n=2, 1/88 instead of 1/5000).

## Verification

- Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679.
- [Successful full build and independent comparator replay](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48515109118).
- Comparator: "Lean default kernel accepts the solution"; "Your solution is okay!"
- Main theorem: wernerHolevo_work_lower_bound. Only propext, Classical.choice, Quot.sound.
- [submission/Solution.lean](submission/Solution.lean) is the exact verified standalone file.
- [check_output.txt](check_output.txt): actual comparator transcript and clearly labeled derived scoring summary.
- [PROOF.md](PROOF.md): mathematical proof of the registered result.
- [EXTENSION.md](EXTENSION.md): stronger quantitative theorem, fully Lean-verified.
- [log.md](log.md): research and actual verification log.
- [trace/verification.md](trace/verification.md): reconstructed redacted record with public development history; not a complete raw session export.

The original official Python wrapper was not executed in its required Physlib environment here. The independent replay checked the same statement, definitions, permitted axioms and Lean kernel; the official checker verdict is pending. For reproduction in the independent pinned environment, run `lake build` and follow the workflow's comparator steps. For official reproduction, obtain the supplied PC-000870 task package, copy submission/Solution.lean into its submission directory, and follow its tests/README.md.

## Sources and scope

- [PC-870](https://openrsi.foundation/openrsi-physics/#commons/p/PC-870) and the supplied registered task.
- [Faist and Renner, arXiv:1709.00506](https://arxiv.org/abs/1709.00506), background on information batteries.
- [Independent submission #440](https://github.com/OpenRSI-Foundation/physics-commons/issues/440), found during final checking. Its first official checker attempt failed. Our initial complete proof-module commit d6542fd834653f7cf68e37bcbfa7205d02147d27 was dated 2026-12-09 19:38:45 UTC, before that issue's posting. No priority claim over its written result is made.

The submission settles the registered formal milestone; the general thermal-operation work-cost problem is not solved. The original benchmark archive is not redistributed. The Alexander record is reported from the supplied task, not independently rechecked in the primary full text.

## Strongest version: completed independent dual-theorem replay

[Run 48519342713](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48519342713) passed the complete twelve-module build, standalone build and comparator for both wernerHolevo_work_lower_bound and wernerHolevo_sharp_work_ratio. The actual kernel printed "Lean default kernel accepts the solution" and "Your solution is okay!". Both theorem axiom lists contain only propext, Classical.choice, Quot.sound. The exact independently checked blob 67b1226aad2a5f5b1c91d0f97ce0e8cf677193cd was promoted to submission/Solution.lean at commit 866f1b5436b7486899add899e25614b842d2d2dd. The original official registered theorem is unchanged; the extra strongest theorem and c=1 corollary are included. The original official Python wrapper remains a separate check; no official JSON is asserted. See check_output.txt for actual transcripts.
