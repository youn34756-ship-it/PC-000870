# PC-870 — finite-dimensional net-work lower bound

## Machine-checked theorem and scope

For the registered exact-information-battery model, let n >= 1, d=3^n, 1 <= r <= s, and let V be an isometry from C^d tensor C^r into C^d tensor C^s. The reference-assisted diamond error is the one in the registered definition. The proved registered theorem gives the explicit universal constant c=1/16:

    epsilon <= 1/(16 d^4)  ==>  s/r >= d/2.

The net work is k_B T ln(s/r) in the task's exact-battery setting. This proves the registered milestone, not the complete classification of thermal implementations of arbitrary quantum channels.

## Proof used in the Lean implementation

Use the three unnormalized alternating qutrit Kraus matrices and their tensor products. Their vectorizations form a frame C with C^* C=2^n I and C C^*=2^n P, where P is the target Choi projection. The projected dilation A is obtained by applying P to each vectorized environmental matrix block. Write D=V-A, N=dr and delta=Tr(D^*D).

1. The normalized maximally entangled input and the effect I-P in the registered diamond test give delta <= N epsilon/2.
2. Write the projected dilation as a sum of the tensor Kraus matrices times their environmental coefficients. Concatenate these coefficients into B with s rows and N columns, and put G=B^*B. The local Gram identity and tensor-product summation give A^*A=2^n L_n(G), where L_n is the tensor extension of L(X)=(Tr(X) I-X^T)/2.
3. If s>=N the result is immediate. Otherwise select a rank-q orthogonal projection Q in the kernel of B with q=N-s. This is obtained from a Hermitian spectral decomposition. Set H=R_n(Q), where R_n is the tensor extension of the inverse R(X)=Tr(X)I-2X^T. The inverse identity, trace pairing symmetry and unitality give Tr(H)=q and Tr(H A^*A)=0.
4. Express R as a signed sum of nine Kraus congruences. The absolute-weight sum sends the identity to 5I locally and hence to 5^n I on the tensor space. Since 0<=Q<=I, both b I+H and b I-H are positive semidefinite for b=5^n. In particular H is Hermitian.
5. Define x=Re Tr(H V^*D) and y=Tr(H D^*D). Expanding A=V-D gives q=2x-y. Positivity gives y>=-b delta. The nonnegative weighted squares of tV-D with weight bI+H and of tV+D with weight bI-H, added together, give
       4t x <= 2b t^2 N + 2b delta.
   Set t=1/(4b), obtaining
       q <= N/4 + (4b^2+b) delta.
6. Since b=5^n<=9^n=d^2 and b>=1, 4b^2+b<=5d^4. The registered error window with c=1/16 therefore implies
       q <= N/4 + 5N/32 = 13N/32 < N/2.
   Thus s/r>=d/2.

All finite-dimensional steps, including the original registered effect test and the rank-defect projector, are formalized in the ten Lean modules. The exact registered theorem is `wernerHolevo_work_lower_bound`. It passed Lean 4.35.0 at commit ad8d7102acecfa81413649de3e5d3bda9fe93130 with only propext, Classical.choice and Quot.sound.

Verification: https://github.com/youn34756-ship-it/PC-000870/actions/runs/48508855972

The stronger analytic error-window estimate explored separately is not asserted to have passed machine verification here. The official gated archive is not redistributed.
