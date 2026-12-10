# Strengthened quantitative theorem (Lean module build verified)

In the registered model let d=3^n and let epsilon be the full diamond error. The following sharper sufficient bound was derived independently during the project:

    s/r >= d [1 - (4^(n+1)+5^n-1) epsilon/2].

It implies s/r >= d/2 for epsilon <= 1/(4^(n+1)+5^n-1), of order d^(-log_3 5). The full inequality and sufficient error window have been formalized in SharpBounds.lean and SharpFinal.lean. Run 48518861954 passed Lean 4.35.0 with only propext, Classical.choice and Quot.sound, including the public theorem wernerHolevo_sharp_work_ratio and c=1 corollary. The original official submission used c=1/16; the stronger independent proof also passed standalone and dual-target comparator replay.

## Derivation

Use the Hilbert–Schmidt orthonormal real antisymmetric local Kraus matrices K_i with entries epsilon_{iab}/sqrt(2), and their n-fold tensor products. Project the dilation V orthogonally onto their span on the system indices, writing A=sum_i K_i tensor B_i, D=V-A, N=dr, delta=||D||_F^2. The normalized maximally entangled input and complement of the target Choi projection give delta<=N epsilon/2, by the same leakage argument formalized in ChoiLeakage.lean.

Concatenate the B_i into a matrix B with s rows and N columns. For G=B*B the local identity K_i* K_j=(delta_ij I-E_ji)/2 gives A*A=L_n(G), where L_n is the tensor product of L(X)=(Tr(X)I-X^T)/2, acting trivially on the bath indices. Its inverse R_n is the tensor product of R(X)=Tr(X)I-2X^T. Both maps are Hermiticity preserving and self-adjoint for the Hilbert–Schmidt inner product; R_n(I)=I.

If s>=N there is nothing to prove. Otherwise choose an orthogonal projection Q of rank q=N-s in ker B and set H=R_n(Q). Then Tr H=q, Tr(H A*A)=Tr(QG)=0 and

    q=2 Re Tr(H V*D)-Tr(H D*D).

For one local factor with an arbitrary auxiliary space, write S=Tr_3 X and Gamma for transpose of the qutrit indices. The Hilbert–Schmidt isometry of Gamma and Tr_3(Gamma X)=S give

    ||I_3 tensor S-2 Gamma X||_F^2
      =3||S||_F^2+4||X||_F^2-4||S||_F^2
      =4||X||_F^2-||S||_F^2.

Iterating yields ||H||_F^2<=4^n ||Q||_F^2=4^n q.

Next set L_-(X)=(Tr(X)I-X^T)/2 and L_+(X)=(Tr(X)I+X^T)/2. These are completely positive: their Kraus matrices are respectively the normalized antisymmetric and symmetric matrix units (including the three diagonal units in the latter). They send I to I and 2I respectively. R=3 L_- - L_+. The positive and negative sums in the tensor expansion of R_n are completely positive and send I to ((5^n+1)/2)I and ((5^n-1)/2)I respectively. Since 0<=Q<=I, it follows that

    H >= -(5^n-1) I/2.

The isometry V*V=I gives ||VH||_F=||H||_F. By Cauchy–Schwarz,

    q <= 2^(n+1) sqrt(q delta)+(5^n-1)delta/2.

Apply 2uv<=u^2/2+2v^2 with u=sqrt(q) and v=2^n sqrt(delta). Rearranging gives

    q <= (4^(n+1)+5^n-1) delta.

Together with the leakage estimate this is the asserted result. In particular 4^(n+1)+5^n-1<=3^(4n) for n>=1, so this written proof also allows c=1 in the registered statement. It is stronger than the initially submitted proof. The c=1 corollary and the full quantitative inequality are now both machine-checked in the modular build.

This improves the sufficient error window, not the exact optimal threshold or the general problem for all channels. The independently submitted analytic work in issue #440 is acknowledged; no priority over that work is asserted. Its published issue gives a different, dimension-dependent sufficient window.


## Lean evidence

- [SharpBounds.lean](SharpBounds.lean): exact local squared norm, tensorized Hilbert–Schmidt bound and sharp signed order bound.
- [SharpFinal.lean](SharpFinal.lean): rank-defect estimate, explicit theorem wernerHolevo_sharp_work_ratio and the c=1 corollary.
- [Successful run 48518861954](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48518861954), commit 11bad93757c528ec04d0f83c390ca7ab81568d18.

## Strongest version: completed independent dual-theorem replay

[Run 48519342713](https://github.com/youn34756-ship-it/PC-000870/actions/runs/48519342713) passed the complete twelve-module build, standalone build and comparator for both wernerHolevo_work_lower_bound and wernerHolevo_sharp_work_ratio. The actual kernel printed "Lean default kernel accepts the solution" and "Your solution is okay!". Both theorem axiom lists contain only propext, Classical.choice, Quot.sound. The exact independently checked blob 67b1226aad2a5f5b1c91d0f97ce0e8cf677193cd was promoted to submission/Solution.lean at commit 866f1b5436b7486899add899e25614b842d2d2dd. The original official registered theorem is unchanged; the extra strongest theorem and c=1 corollary are included. The original official Python wrapper remains a separate check; no official JSON is asserted. See check_output.txt for actual transcripts.
