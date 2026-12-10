# Research and verification log — PC-870

## Problem and scope

The supplied PC-000870 task was read, including its registered model, theorem, and verifier settings. The goal is an attained universal inverse-fourth-power diamond-error window for tensor powers of the qutrit Werner–Holevo channel with an exact information battery. The full theorem is a rank-ratio statement. This does not settle the broader classification problem for thermal operations.

## Development

- Begin with the tensor Kraus frame, Choi projection, and a kernel projector of the environmental Gram matrix.
- Establish an exact leakage bound from the registered normalized-input/effect error test.
- Develop a signed completely positive representation of the inverse tensor map and use nonnegative weighted squares for the rank estimate.
- A separately derived sharper analytical window was explored; it is not part of this machine-checked claim.
- Pin Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679.

## Actual CI history

| Run | Outcome |
|---|---|
| [48388342021](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48388342021) | Model, kernel projection, trace and local algebra built; tensor sum matching failed. |
| [48506484183](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48506484183) | Explicit tensor product sums fixed; local equality normalization remained. |
| [48506884734](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48506884734) | Tensor algebra passed; Choi projection and normalized-state simplification remained. |
| [48507281355](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48507281355) | Choi projection and output formula passed; normalization needed one final identity. |
| [48507593205](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48507593205) | Choi leakage module fully passed; tensor maps needed reindexing. |
| [48508053392](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48508053392) | Global Gram and trace symmetry passed; inverse map unitality needed sum matching. |
| [48508354086](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48508354086) | Tensor maps fully passed; signed tensor congruence needed explicit index types and sums. |
| [48508855972](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48508855972) | All ten proof modules built; registered theorem uses only propext, Classical.choice, Quot.sound. |
| [48509543235](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48509543235) | Standalone compilation passed; comparator reported a mismatch in the elaborated Choi definition. |

The last mismatch is addressed by putting the model definitions first in the standalone file, in the same elaboration context as the challenge. No condition, definition body, or theorem statement is weakened. The official archive is not redistributed.

## Literature and competing submission

The record window 1/(16 d^6) and the exact-battery reduction are taken from the supplied PC-870 task. Faist and Renner, arXiv:1709.00506, was opened for the battery context. The Alexander preprint cited in the task (arXiv:2612.02405v1) could not be reopened in this submission session, so no independent full-text literature check of that record is asserted.

Independent submission [#440](https://github.com/OpenRSI-Foundation/physics-commons/issues/440), dated 2026-12-10, was found on rechecking the public issues. Its written argument claims a tensor-power improvement, and the official automatic check reported valid=false on its first attempt. This submission does not claim priority over that independently submitted analytic argument. The present goal is a complete machine-checkable proof of the registered statement.

## Reproduction

Run `lake build` and follow the CI's standalone/comparator steps. For the original official wrapper use the separately obtained PC-000870 task package, copy this repository's submission/Solution.lean into its submission directory, and follow the supplied tests/README.md in the specified Lean environment.

## Final independent verification (2026-12-10)

[Run 48515109118](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48515109118) succeeded in all three stages: full module build, standalone submission build, and the registered Lean comparator replay. The actual comparator printed `Lean default kernel accepts the solution` and `Your solution is okay!`. The registered theorem depends only on propext, Classical.choice and Quot.sound. The tested submission file and current submission file have identical blob SHA fceabdb8db0c0b13596a0401f3a7d73d2343e705. See [check_output.txt](./check_output.txt) for the actual transcript (independent replay, not the original Python wrapper) and the derived score summary. The official Python-wrapper verdict remains pending.

## Strengthened proof development (2026-12-10)

- [48517884140](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48517884140): exact local inverse squared-norm identity passed; three tensor-sum/scalar normalization errors remained.
- [48518432810](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48518432810): SharpBounds compiled completely, including the tensor Hilbert–Schmidt estimate and sharp order bound, with only the three permitted axioms; SharpFinal had two final algebraic rewriting errors.
- [48518861954](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48518861954): all twelve modules compiled successfully at commit 11bad93757c528ec04d0f83c390ca7ab81568d18. The actual printed axioms of the explicit stronger theorem wernerHolevo_sharp_work_ratio, the sufficient error window and c=1 corollary are [propext, Classical.choice, Quot.sound].

The stronger independent theorem proves s/r >= d(1-(4^(n+1)+5^n-1) epsilon/2). Its sufficient error window is 1/(4^(n+1)+5^n-1). This is not a claim of optimality of that threshold. The original official registered statement is preserved. Standalone dual-target comparator verification is configured separately before replacing the submitted file.

## Strongest version: completed independent dual-theorem replay

[Run 48519342713](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48519342713) passed the complete twelve-module build, standalone build and comparator for both wernerHolevo_work_lower_bound and wernerHolevo_sharp_work_ratio. The actual kernel printed "Lean default kernel accepts the solution" and "Your solution is okay!". Both theorem axiom lists contain only propext, Classical.choice, Quot.sound. The exact independently checked blob 67b1226aad2a5f5b1c91d0f97ce0e8cf677193cd was promoted to submission/Solution.lean at commit 866f1b5436b7486899add899e25614b842d2d2dd. The original official registered theorem is unchanged; the extra strongest theorem and c=1 corollary are included. The original official Python wrapper remains a separate check; no official JSON is asserted. See check_output.txt for actual transcripts.
