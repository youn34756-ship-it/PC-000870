import Mathlib

open scoped BigOperators Matrix ComplexOrder

namespace PhysicsCommons.PC000870.TraceEstimate

noncomputable section
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

def trR (M : Matrix n n ℂ) : ℝ := M.trace.re

@[simp] theorem trR_add (A B : Matrix n n ℂ) :
    trR (A+B) = trR A + trR B := by simp [trR, Matrix.trace_add]

@[simp] theorem trR_sub (A B : Matrix n n ℂ) :
    trR (A-B) = trR A - trR B := by simp [trR, Matrix.trace_sub]

@[simp] theorem trR_smul (t : ℝ) (A : Matrix n n ℂ) :
    trR (t • A) = t * trR A := by
  simp [trR, Matrix.trace_smul, Complex.real_smul]

@[simp] theorem trR_one : trR (1 : Matrix n n ℂ) = (Fintype.card n : ℝ) := by
  simp [trR, Matrix.trace_one]

@[simp] theorem trR_zero : trR (0 : Matrix n n ℂ) = 0 := by
  simp [trR]

@[simp] theorem trR_adjoint (A : Matrix n n ℂ) :
    trR Aᴴ = trR A := by simp [trR, Matrix.trace_conjTranspose, Complex.star_def]

theorem trR_mul_comm (A : Matrix n p ℂ) (B : Matrix p n ℂ) :
    trR (A*B) = trR (B*A) := by rw [trR,trR,Matrix.trace_mul_comm]

theorem trR_cross (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (X Y : Matrix p n ℂ) :
    trR (H*(Xᴴ*Y)) = trR (H*(Yᴴ*X)) := by
  calc
    _ = trR ((H*(Xᴴ*Y))ᴴ) := (trR_adjoint _).symm
    _ = trR ((Yᴴ*X)*H) := by simp [Matrix.conjTranspose_mul,hH.eq]
    _ = _ := trR_mul_comm _ _

theorem trR_psd_nonneg (T : Matrix n n ℂ) (hT : T.PosSemidef) : 0 ≤ trR T :=
  (Complex.nonneg_iff.mp hT.trace_nonneg).1

theorem trR_weighted_nonneg (T : Matrix n n ℂ) (hT : T.PosSemidef)
    (X : Matrix p n ℂ) : 0 ≤ trR (T*(Xᴴ*X)) := by
  classical
  have h := trR_psd_nonneg (X*T*Xᴴ) (hT.mul_mul_conjTranspose_same X)
  calc
    0 ≤ trR (X*T*Xᴴ) := h
    _ = trR (X*(T*Xᴴ)) := by rw [Matrix.mul_assoc]
    _ = trR ((T*Xᴴ)*X) := trR_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

/-- The weighted completion of the square, with a genuinely arbitrary bath. -/
theorem weighted_matrix_square (V Z : Matrix p n ℂ) (K T U : Matrix n n ℂ)
    (t : ℝ) (hV : Vᴴ*V=1) (hK : K.IsHermitian) (hU : U.IsHermitian)
    (hT : T.PosSemidef) (hTU : T*U=1) :
    -trR (T*(Zᴴ*Z)) - 2*t*trR (K*(Vᴴ*Z)) ≤ t^2*trR (U*(K*K)) := by
  let W := V*K*U
  have hz : T*(Wᴴ*Z) = K*(Vᴴ*Z) := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hU.eq,hK.eq]
    calc
      _ = (T*U)*K*Vᴴ*Z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTU,one_mul]; simp only [Matrix.mul_assoc]
  have hc : trR (T*(Zᴴ*W)) = trR (K*(Vᴴ*Z)) := by
    rw [trR_cross T hT.isHermitian Z W,hz]
  have hww : T*(Wᴴ*W) = (K*K)*U := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hU.eq,hK.eq]
    calc
      _ = (T*U)*K*(Vᴴ*V)*K*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTU,hV,one_mul,mul_one]
  have hp := trR_weighted_nonneg T hT (Z+t • W)
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trR_add,trR_smul] at hp
  rw [hc,hz,hww,trR_mul_comm (K*K) U] at hp
  nlinarith

/-- The first quadratic expansion for the skew part, after separating its
    isometric component. All hypotheses are exact matrix or trace equalities. -/
theorem shifted_trace_identity (V A : Matrix p n ℂ) (H K : Matrix n n ℂ)
    (c s : ℝ) (hcs : s*(1+c)=1) (hV : Vᴴ*V=1)
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hKH : H=K+(1/2 : ℝ) • 1)
    (horth : trR (Vᴴ*A) = trR (Aᴴ*A))
    (hzero : trR (H*(Aᴴ*A))=0) :
    let D : Matrix n n ℂ := 1+(2*c) • H
    let Z := A-s • V
    trR (Aᴴ*A) =
      s*(Fintype.card n : ℝ) - 2*c*s^2*trR K -
      4*c*s*trR (K*(Vᴴ*Z)) - trR (D*(Zᴴ*Z)) := by
  dsimp only
  have hcross : trR (Vᴴ*A) = trR (Aᴴ*V) := by
    calc
      _ = trR ((Vᴴ*A)ᴴ) := (trR_adjoint _).symm
      _ = _ := by simp [Matrix.conjTranspose_mul]
  have hcrossH := trR_cross H hH V A
  have hcrossK := trR_cross K hK V A
  have hHA : trR (H*(Vᴴ*A)) = trR (K*(Vᴴ*A)) + (1/2)*trR (Vᴴ*A) := by
    rw [hKH,Matrix.add_mul,Matrix.smul_mul,one_mul,trR_add,trR_smul]
  have htrH : trR H = trR K + (1/2)*(Fintype.card n : ℝ) := by
    rw [hKH,trR_add,trR_smul,trR_one]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,trR_add,trR_sub,trR_smul,hV,
    trR_one,mul_one,hzero]
  rw [← hcross,← hcrossH,hHA,htrH,horth]
  have hs : s^2*(1+c)=s := by linear_combination s*hcs
  nlinarith [hcs,hs, congrArg (fun x : ℝ => x*trR (Aᴴ*A)) hcs,
    congrArg (fun x : ℝ => x*(Fintype.card n : ℝ)) hs]

#print axioms weighted_matrix_square
#print axioms shifted_trace_identity

end
end PhysicsCommons.PC000870.TraceEstimate
