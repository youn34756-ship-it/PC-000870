import Mathlib

namespace PC000870
open scoped BigOperators ComplexOrder Matrix

abbrev Qutrits (n : ℕ) := Fin n → Fin 3
abbrev ChoiMatrix (n : ℕ) := Matrix (Qutrits n × Qutrits n) (Qutrits n × Qutrits n) ℂ

-- Definitions for the registered finite-dimensional model.
noncomputable def wernerHolevoChoi (n : ℕ) : ChoiMatrix n :=
  fun (i, a) (j, b) => ∏ k : Fin n,
    ((if i k = j k ∧ a k = b k then (1 : ℂ) else 0) -
      (if i k = b k ∧ a k = j k then 1 else 0)) / 2

noncomputable def dilationChoi {n r s : ℕ}
    (V : Matrix (Qutrits n × Fin s) (Qutrits n × Fin r) ℂ) : ChoiMatrix n :=
  fun (i, a) (j, b) => (r : ℂ)⁻¹ * ∑ t : Fin s, ∑ u : Fin r,
    V (a, t) (i, u) * star (V (b, t) (j, u))

def outputWithReference {n : ℕ} (J : ChoiMatrix n)
    (ψ : Qutrits n × Qutrits n → ℂ) : ChoiMatrix n :=
  fun (x, a) (y, b) => ∑ i : Qutrits n, ∑ j : Qutrits n,
    ψ (x, i) * star (ψ (y, j)) * J (i, a) (j, b)

def diamondErrorAtMost {n : ℕ} (J K : ChoiMatrix n) (ε : ℝ) : Prop :=
  ∀ (ψ : Qutrits n × Qutrits n → ℂ), (∑ x, Complex.normSq (ψ x)) = 1 →
    ∀ (E : ChoiMatrix n), E.PosSemidef → (1 - E).PosSemidef →
      2 * |(Matrix.trace (E * outputWithReference (J - K) ψ)).re| ≤ ε

end PC000870

section PC870ModuleMatrixIdentities

open scoped BigOperators Matrix ComplexOrder

namespace PhysicsCommons.PC000870.MatrixIdentities

noncomputable section
variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- Swap the system labels, without swapping either bath label. -/
def sysTranspose (M : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    Matrix (Fin 3 × b) (Fin 3 × a) ℂ :=
  fun i j => M (j.1,i.2) (i.1,j.2)

/-- Unnormalized partial trace over the three-dimensional system. -/
def partialTrace (M : Matrix (Fin 3 × a) (Fin 3 × b) ℂ) :
    Matrix a b ℂ :=
  fun i j => ∑ s : Fin 3, M (s,i) (s,j)

@[simp] theorem sysTranspose_involutive
    (M : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    sysTranspose (sysTranspose M) = M := by
  ext i j
  rfl

@[simp] theorem partialTrace_sysTranspose
    (M : Matrix (Fin 3 × a) (Fin 3 × b) ℂ) :
    partialTrace (sysTranspose M) = partialTrace M := by
  rfl

/-- A stronger form of the partial-trace identity used for the projection square. -/
theorem partialTrace_mul_sysTranspose
    (M : Matrix (Fin 3 × a) (Fin 3 × b) ℂ)
    (N : Matrix (Fin 3 × b) (Fin 3 × c) ℂ) :
    partialTrace (sysTranspose M * sysTranspose N) = partialTrace (M * N) := by
  classical
  ext i j
  simp only [partialTrace, Matrix.mul_apply, sysTranspose, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem partialTrace_projection_square
    (Q : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) (hQ : Q * Q = Q) :
    partialTrace (sysTranspose Q * sysTranspose Q) = partialTrace Q := by
  rw [partialTrace_mul_sysTranspose, hQ]

theorem trace_partialTrace (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    Matrix.trace (partialTrace M) = Matrix.trace M := by
  classical
  simp only [Matrix.trace, Matrix.diag, partialTrace, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem trace_mul_sysTranspose
    (M : Matrix (Fin 3 × a) (Fin 3 × b) ℂ)
    (N : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    Matrix.trace (sysTranspose M * sysTranspose N) = Matrix.trace (M * N) := by
  rw [← trace_partialTrace, partialTrace_mul_sysTranspose, trace_partialTrace]

def skewPart (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    Matrix (Fin 3 × b) (Fin 3 × a) ℂ :=
  fun i j => (V i j - sysTranspose V i j)/2

theorem skewPart_anti (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    sysTranspose (skewPart V) = -skewPart V := by
  ext i j
  simp only [sysTranspose, skewPart, Matrix.neg_apply]
  ring

theorem skewPart_diag (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ)
    (i : Fin 3) (x : b) (y : a) : skewPart V (i,x) (i,y) = 0 := by
  simp [skewPart, sysTranspose]

/-- Blocks indexed by the omitted system label. -/
def blocks (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    Matrix b (Fin 3 × a) ℂ :=
  fun x j =>
    if j.1 = 0 then skewPart V (1,x) (2,j.2)
    else if j.1 = 1 then skewPart V (2,x) (0,j.2)
    else skewPart V (0,x) (1,j.2)

/-- I_3 tensor T. -/
def bathLift (T : Matrix a a ℂ) : Matrix (Fin 3 × a) (Fin 3 × a) ℂ :=
  fun i j => if i.1 = j.1 then T i.2 j.2 else 0

/-- Recover every skew block from the three independent blocks. -/
theorem skewPart_blocks (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ)
    (i j : Fin 3) (x : b) (y : a) :
    skewPart V (i,x) (j,y) =
      if i = j then 0 else
      if i = 0 ∧ j = 1 then blocks V x (2,y) else
      if i = 1 ∧ j = 2 then blocks V x (0,y) else
      if i = 2 ∧ j = 0 then blocks V x (1,y) else
      if i = 1 ∧ j = 0 then -blocks V x (2,y) else
      if i = 2 ∧ j = 1 then -blocks V x (0,y) else -blocks V x (1,y) := by
  fin_cases i <;> fin_cases j <;> simp [blocks, skewPart, sysTranspose] <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem skew_gram_identity (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    (skewPart V)ᴴ * skewPart V =
      bathLift (partialTrace ((blocks V)ᴴ * blocks V)) -
        sysTranspose ((blocks V)ᴴ * blocks V) := by
  classical
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Fintype.sum_prod_type, partialTrace, sysTranspose, bathLift]
  simp only [Fin.sum_univ_three, skewPart_blocks]
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_neg_distrib, star_neg] <;> abel

/-- The inverse of the three independent skew block extraction. -/
def skewFromBlocks (B : Matrix b (Fin 3 × a) ℂ) :
    Matrix (Fin 3 × b) (Fin 3 × a) ℂ :=
  fun i j =>
    if i.1 = j.1 then 0 else
    if i.1 = 0 ∧ j.1 = 1 then B i.2 (2,j.2) else
    if i.1 = 1 ∧ j.1 = 2 then B i.2 (0,j.2) else
    if i.1 = 2 ∧ j.1 = 0 then B i.2 (1,j.2) else
    if i.1 = 1 ∧ j.1 = 0 then -B i.2 (2,j.2) else
    if i.1 = 2 ∧ j.1 = 1 then -B i.2 (0,j.2) else -B i.2 (1,j.2)

theorem skewPart_eq_fromBlocks (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    skewPart V = skewFromBlocks (blocks V) := by
  ext i j
  exact skewPart_blocks V i.1 j.1 i.2 j.2

set_option maxHeartbeats 3000000 in
theorem fromBlocks_gram (B : Matrix b (Fin 3 × a) ℂ) :
    (skewFromBlocks B)ᴴ * skewFromBlocks B =
      bathLift (partialTrace (Bᴴ * B)) - sysTranspose (Bᴴ * B) := by
  classical
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, partialTrace, sysTranspose,
      bathLift, skewFromBlocks, Finset.sum_neg_distrib, star_neg] <;> abel

section LiftTrace

variable [DecidableEq a]

@[simp] theorem bathLift_one :
    bathLift (1 : Matrix a a ℂ) = 1 := by
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  by_cases h : i = j <;> simp [bathLift, Matrix.one_apply, h]

@[simp] theorem bathLift_add (A B : Matrix a a ℂ) :
    bathLift (A+B) = bathLift A + bathLift B := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [bathLift,h]

@[simp] theorem bathLift_sub (A B : Matrix a a ℂ) :
    bathLift (A-B) = bathLift A - bathLift B := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [bathLift,h]

@[simp] theorem bathLift_smul (t : ℝ) (A : Matrix a a ℂ) :
    bathLift (t • A) = t • bathLift A := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [bathLift,h]

@[simp] theorem bathLift_adjoint (A : Matrix a a ℂ) :
    (bathLift A)ᴴ = bathLift Aᴴ := by
  ext i j
  by_cases h : i.1 = j.1
  · simp [bathLift,h,Matrix.conjTranspose_apply]
  · simp [bathLift,h,Ne.symm h,Matrix.conjTranspose_apply]

@[simp] theorem bathLift_mul (A B : Matrix a a ℂ) :
    bathLift A * bathLift B = bathLift (A*B) := by
  classical
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,bathLift,Fintype.sum_prod_type,Fin.sum_univ_three]

@[simp] theorem partialTrace_add (A B : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    partialTrace (A+B) = partialTrace A + partialTrace B := by
  ext i j
  simp [partialTrace,Finset.sum_add_distrib]

@[simp] theorem partialTrace_sub (A B : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    partialTrace (A-B) = partialTrace A - partialTrace B := by
  ext i j
  simp [partialTrace,Finset.sum_sub_distrib]

@[simp] theorem partialTrace_smul (t : ℝ) (A : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    partialTrace (t • A) = t • partialTrace A := by
  ext i j
  simp [partialTrace,Finset.smul_sum]

@[simp] theorem partialTrace_bathLift (T : Matrix a a ℂ) :
    partialTrace (bathLift T) = (3 : ℝ) • T := by
  ext i j
  simp [partialTrace,bathLift,Fin.sum_univ_three] <;> ring

@[simp] theorem partialTrace_one :
    partialTrace (1 : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) = (3 : ℝ) • (1 : Matrix a a ℂ) := by
  rw [← bathLift_one,partialTrace_bathLift]

theorem partialTrace_mul_bathLift (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ)
    (T : Matrix a a ℂ) :
    partialTrace (M * bathLift T) = partialTrace M * T := by
  classical
  ext i j
  simp [partialTrace,bathLift,Matrix.mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_three,add_mul,Finset.sum_add_distrib]

theorem partialTrace_bathLift_mul (T : Matrix a a ℂ)
    (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    partialTrace (bathLift T * M) = T * partialTrace M := by
  classical
  ext i j
  simp [partialTrace,bathLift,Matrix.mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_three,mul_add,Finset.sum_add_distrib]

theorem trace_bathLift_mul (T : Matrix a a ℂ)
    (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    (bathLift T * M).trace = (T * partialTrace M).trace := by
  rw [← trace_partialTrace,partialTrace_bathLift_mul]

theorem trace_mul_bathLift (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ)
    (T : Matrix a a ℂ) :
    (M * bathLift T).trace = (partialTrace M * T).trace := by
  rw [← trace_partialTrace,partialTrace_mul_bathLift]

theorem partialTrace_posSemidef (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ)
    (hM : M.PosSemidef) : (partialTrace M).PosSemidef := by
  classical
  have h : partialTrace M = ∑ s : Fin 3,
      M.submatrix (fun i : a => (s,i)) (fun i : a => (s,i)) := by
    ext i j
    simp [partialTrace,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun s _ => hM.submatrix _)

theorem reduction_of_projection
    (Q : Matrix (Fin 3 × a) (Fin 3 × a) ℂ)
    (hQ : Q.IsHermitian) (hQ2 : Q*Q=Q) :
    (bathLift (partialTrace Q) - sysTranspose Q).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (skewFromBlocks Q)
  rw [fromBlocks_gram,hQ.eq,hQ2] at h
  exact h

end LiftTrace

#print axioms fromBlocks_gram
#print axioms partialTrace_bathLift_mul
#print axioms reduction_of_projection

#print axioms partialTrace_mul_sysTranspose
#print axioms trace_mul_sysTranspose
#print axioms skew_gram_identity
end
end PhysicsCommons.PC000870.MatrixIdentities

end PC870ModuleMatrixIdentities

section PC870ModuleTraceEstimate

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

end PC870ModuleTraceEstimate

section PC870ModuleLocalAlgebra

open scoped BigOperators Matrix ComplexOrder
open PhysicsCommons.PC000870.MatrixIdentities

namespace PC870Development
noncomputable section

def alt3 (i a b : Fin 3) : ℤ :=
  if i = a ∨ a = b ∨ b = i then 0 else
    if (i = 0 ∧ a = 1 ∧ b = 2) ∨ (i = 1 ∧ a = 2 ∧ b = 0) ∨
      (i = 2 ∧ a = 0 ∧ b = 1) then 1 else -1

def localSkew (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => (alt3 i a b : ℂ)

set_option maxHeartbeats 3000000 in
theorem local_skew_gram (i j a b : Fin 3) :
    ((localSkew i)ᴴ * localSkew j) a b =
      (if i = j ∧ a = b then (1 : ℂ) else 0) -
      (if i = b ∧ j = a then (1 : ℂ) else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [localSkew, alt3, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three]

set_option maxHeartbeats 3000000 in
theorem local_skew_choi (i a j b : Fin 3) :
    (∑ k : Fin 3, localSkew k a i * star (localSkew k b j)) =
      (if i = j ∧ a = b then (1 : ℂ) else 0) -
      (if i = b ∧ a = j then (1 : ℂ) else 0) := by
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [localSkew, alt3, Fin.sum_univ_three]

section OneSite
variable {a : Type*} [Fintype a] [DecidableEq a]

abbrev Block (a : Type*) := Matrix (Fin 3 × a) (Fin 3 × a) ℂ

@[simp] theorem sysTranspose_bathLift (T : Matrix a a ℂ) :
    sysTranspose (bathLift T) = bathLift T := by
  ext i j
  simp [sysTranspose,bathLift,eq_comm]

@[simp] theorem sysTranspose_sub (X Y : Block a) :
    sysTranspose (X-Y) = sysTranspose X - sysTranspose Y := rfl

@[simp] theorem sysTranspose_smul (c : ℝ) (X : Block a) :
    sysTranspose (c • X) = c • sysTranspose X := rfl

def forwardMap (X : Block a) : Block a :=
  (1/2 : ℝ) • (bathLift (partialTrace X) - sysTranspose X)

def inverseMap (X : Block a) : Block a :=
  bathLift (partialTrace X) - (2 : ℝ) • sysTranspose X

theorem forward_inverse (X : Block a) :
    forwardMap (inverseMap X) = X := by
  simp only [forwardMap,inverseMap,partialTrace_sub,partialTrace_smul,
    partialTrace_bathLift,partialTrace_sysTranspose,bathLift_sub,bathLift_smul,
    sysTranspose_sub,sysTranspose_smul,sysTranspose_bathLift,
    sysTranspose_involutive,smul_sub,smul_smul]
  module

theorem inverse_forward (X : Block a) :
    inverseMap (forwardMap X) = X := by
  simp only [forwardMap,inverseMap,partialTrace_sub,partialTrace_smul,
    partialTrace_bathLift,partialTrace_sysTranspose,bathLift_sub,bathLift_smul,
    sysTranspose_sub,sysTranspose_smul,sysTranspose_bathLift,
    sysTranspose_involutive,smul_sub,smul_smul]
  module

end OneSite

theorem rank_defect_scalar (q δ t b x y z : ℝ) (ht : 0 < t)
    (hq : q = 2*x-y) (hz : z ≤ t*q)
    (horder : -b*δ ≤ y) (hsquare : 0 ≤ z-4*t*x+4*t^2*δ) :
    q ≤ (4*t+2*b)*δ := by
  have hmul : 0 ≤ t*(q/2+2*t*δ-2*x) := by nlinarith [hz,hsquare]
  have hcross : 2*x ≤ q/2+2*t*δ := by
    by_contra! hn
    have hneg : q/2+2*t*δ-2*x < 0 := by linarith
    exact (not_lt_of_ge hmul) (mul_neg_of_pos_of_neg ht hneg)
  linarith [hq,hcross,horder]

def errorCoefficient (n : ℕ) : ℝ := 4^(n+1)+5^n-1

theorem errorCoefficient_le_d4 (n : ℕ) (hn : 0 < n) :
    errorCoefficient n ≤ ((3 : ℝ)^n)^4 := by
  have h49 : (4:ℝ)^n ≤ (9:ℝ)^n := by gcongr <;> norm_num
  have h59 : (5:ℝ)^n ≤ (9:ℝ)^n := by gcongr <;> norm_num
  have h9 : (9:ℝ) ≤ 9^n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [pow_succ]
    have hk : (1:ℝ) ≤ 9^k := one_le_pow₀ (by norm_num)
    nlinarith
  have heq : (9:ℝ)^n = ((3:ℝ)^n)^2 := by
    rw [pow_two, ← mul_pow]
    norm_num
  calc
    errorCoefficient n ≤ 5*(9:ℝ)^n := by
      unfold errorCoefficient
      rw [pow_succ]
      linarith
    _ ≤ ((9:ℝ)^n)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ (9:ℝ)^n by positivity) (show 0 ≤ 9^n-5 by linarith)]
    _ = _ := by rw [heq]; ring

theorem ratio_of_leakage (d r s C δ ε : ℝ) (hd : 0 < d) (hr : 0 < r)
    (hC : 0 ≤ C) (hδ : δ ≤ d*r*ε/2) (hq : d*r-s ≤ C*δ)
    (he : C*ε ≤ 1) : d/2 ≤ s/r := by
  have h1 := mul_le_mul_of_nonneg_left hδ hC
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ d*r/2 by positivity)
  apply (le_div_iff₀ hr).2
  nlinarith [h1,h2,hq]

#print axioms local_skew_gram
#print axioms local_skew_choi
#print axioms forward_inverse
#print axioms inverse_forward
#print axioms rank_defect_scalar
#print axioms errorCoefficient_le_d4
#print axioms ratio_of_leakage

end
end PC870Development

end PC870ModuleLocalAlgebra

section PC870ModuleKernelProjection

open scoped BigOperators Matrix ComplexOrder
open Unitary

namespace PhysicsCommons.PC000870

noncomputable section

/-- A prescribed-rank projector in the Gram kernel, for arbitrary finite input and output indices. -/
theorem exists_kernel_projector {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] (B : Matrix b a ℂ) (q : ℕ)
    (hq : q + Fintype.card b ≤ Fintype.card a) :
    ∃ Q : Matrix a a ℂ,
      Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = (q : ℂ) ∧
      (Bᴴ * B) * Q = 0 := by
  classical
  let G := Bᴴ * B
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hrank : G.rank ≤ Fintype.card b := by
    dsimp [G]
    rw [Matrix.rank_conjTranspose_mul_self]
    simpa using Matrix.rank_le_card_height B
  let Z := Finset.univ.filter (fun i : a => hG.eigenvalues i = 0)
  have hcard : q ≤ Z.card := by
    have hr := hG.rank_eq_card_non_zero_eigs
    have hs := Fintype.card_subtype_compl (fun i : a => hG.eigenvalues i ≠ 0)
    have hz : Fintype.card {i : a // ¬ hG.eigenvalues i ≠ 0} = Z.card := by
      simp [Z, Fintype.card_subtype]
    rw [hz, ← hr] at hs
    omega
  obtain ⟨J,hJ,hJcard⟩ := Finset.exists_subset_card_eq hcard
  let U : Matrix (a) (a) ℂ := hG.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    exact Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := by
    exact Unitary.coe_mul_star_self hG.eigenvectorUnitary
  let E := Matrix.diagonal (fun i : a => if i ∈ J then (1 : ℂ) else 0)
  let L := Matrix.diagonal (fun i : a => (hG.eigenvalues i : ℂ))
  have hE : Eᴴ = E := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ J <;> simp [E,hi]
    · simp [E, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hE2 : E * E = E := by
    simp only [E, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  have hEL : L * E = 0 := by
    rw [show (0 : Matrix (a) (a) ℂ) =
      Matrix.diagonal (fun _ => (0 : ℂ)) by simp]
    simp only [L,E,Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i ∈ J
    · have hz : hG.eigenvalues i = 0 := by
        simpa [Z] using hJ hi
      simp [hi,hz]
    · simp [hi]
  have htrace : E.trace = (q : ℂ) := by
    simp [E, Matrix.trace_diagonal, Finset.sum_boole, hJcard]
  have hspec : G = U * L * Uᴴ := by
    change G = U * L * star U
    simpa only [conjStarAlgAut_apply, U, L, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hG.spectral_theorem
  let Q := U * E * Uᴴ
  have hQ : Q.IsHermitian := by
    change (U * E * Uᴴ)ᴴ = U * E * Uᴴ
    simp [Matrix.conjTranspose_mul, hE, Matrix.mul_assoc]
  refine ⟨Q,hQ,?_,?_,?_⟩
  · dsimp [Q]
    calc
      U * E * Uᴴ * (U * E * Uᴴ) = U * E * (Uᴴ * U) * E * Uᴴ := by noncomm_ring
      _ = U * E * Uᴴ := by rw [hU, mul_one, mul_assoc U E E, hE2]
  · dsimp [Q]
    rw [Matrix.trace_mul_cycle, hU, one_mul, htrace]
  · change G * Q = 0
    rw [hspec]
    dsimp [Q]
    calc
      U * L * Uᴴ * (U * E * Uᴴ) = U * L * (Uᴴ * U) * E * Uᴴ := by noncomm_ring
      _ = 0 := by rw [hU, mul_one, mul_assoc U L E, hEL, mul_zero, zero_mul]

#print axioms exists_kernel_projector

end
end PhysicsCommons.PC000870

end PC870ModuleKernelProjection

section PC870ModuleTensorAlgebra

open scoped BigOperators Matrix ComplexOrder
open PC000870

namespace PC870Development
noncomputable section

theorem sum_qutrit_prod {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → Fin 3 → R) :
    (∑ x : Qutrits n, ∏ k, f k (x k)) = ∏ k, ∑ a : Fin 3, f k a :=
  (Fintype.prod_sum f).symm

theorem sum_qutrit_pair_prod {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → Fin 3 → Fin 3 → R) :
    (∑ x : Qutrits n × Qutrits n, ∏ k, f k (x.1 k) (x.2 k)) =
      ∏ k, ∑ a : Fin 3, ∑ b : Fin 3, f k a b := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x : Qutrits n, ∏ k, ∑ b : Fin 3, f k (x k) b := by
      apply Finset.sum_congr rfl
      intro x _
      exact sum_qutrit_prod (fun k b => f k (x k) b)
    _ = _ := sum_qutrit_prod (fun k a => ∑ b : Fin 3, f k a b)

theorem prod_delta {n : ℕ} (x y : Qutrits n) :
    (∏ k, if x k = y k then (1 : ℂ) else 0) = if x=y then 1 else 0 := by
  classical
  by_cases h : x=y
  · subst y
    simp
  · rw [if_neg h]
    have he : ∃ k, x k ≠ y k := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨k,hk⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem prod_delta_pair {n : ℕ} (x y : Qutrits n × Qutrits n) :
    (∏ k, if x.1 k = y.1 k ∧ x.2 k = y.2 k then (1 : ℂ) else 0) =
      if x=y then 1 else 0 := by
  classical
  have h : (∏ k, if x.1 k = y.1 k ∧ x.2 k = y.2 k then (1 : ℂ) else 0) =
      (∏ k, if x.1 k = y.1 k then (1 : ℂ) else 0) *
      (∏ k, if x.2 k = y.2 k then (1 : ℂ) else 0) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    by_cases h₁ : x.1 k = y.1 k <;> by_cases h₂ : x.2 k = y.2 k <;> simp [h₁,h₂]
  rw [h,prod_delta,prod_delta]
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  by_cases h₁ : a=c <;> by_cases h₂ : b=d <;> simp [h₁,h₂]

set_option maxHeartbeats 3000000 in
theorem local_frame_orthogonality (i j : Fin 3) :
    (∑ x : Fin 3, ∑ y : Fin 3, star (localSkew i y x) * localSkew j y x) =
      if i=j then (2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [localSkew,alt3,Fin.sum_univ_three]

def tensorSkew {n : ℕ} (k : Qutrits n) : Matrix (Qutrits n) (Qutrits n) ℂ :=
  fun a i => ∏ z : Fin n, localSkew (k z) (a z) (i z)

def krausFrame (n : ℕ) : Matrix (Qutrits n × Qutrits n) (Qutrits n) ℂ :=
  fun x k => tensorSkew k x.2 x.1

def fwdKernel (a b i j : Fin 3) : ℂ :=
  ((if a=b ∧ i=j then 1 else 0) - (if a=j ∧ b=i then 1 else 0))/2

def invKernel (a b i j : Fin 3) : ℂ :=
  (if a=b ∧ i=j then 1 else 0) - 2*(if a=j ∧ b=i then 1 else 0)

def tensorKernel {n : ℕ} (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)
    (a b i j : Qutrits n) : ℂ :=
  ∏ k, f (a k) (b k) (i k) (j k)

theorem tensor_skew_gram {n : ℕ} (i j a b : Qutrits n) :
    ((tensorSkew i)ᴴ * tensorSkew j) a b =
      ∏ k : Fin n, (2:ℂ)*fwdKernel (a k) (b k) (i k) (j k) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,tensorSkew,star_prod,
    ← Finset.prod_mul_distrib]
  rw [sum_qutrit_prod (fun k x => star (localSkew (i k) x (a k)) * localSkew (j k) x (b k))]
  apply Finset.prod_congr rfl
  intro k _
  have h := local_skew_gram (i k) (j k) (a k) (b k)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at h
  rw [h]
  unfold fwdKernel
  have h₁ : (i k = j k ∧ a k = b k) ↔ (a k = b k ∧ i k = j k) := and_comm
  have h₂ : (i k = b k ∧ j k = a k) ↔ (a k = j k ∧ b k = i k) := by
    constructor
    · rintro ⟨hi,hj⟩
      exact ⟨hj.symm,hi.symm⟩
    · rintro ⟨ha,hb⟩
      exact ⟨hb.symm,ha.symm⟩
  simp only [h₁,h₂]
  ring

theorem frame_gram (n : ℕ) :
    (krausFrame n)ᴴ * krausFrame n = (2:ℂ)^n • 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,krausFrame,tensorSkew,
    star_prod,← Finset.prod_mul_distrib]
  rw [sum_qutrit_pair_prod (fun k x y => star (localSkew (i k) y x) * localSkew (j k) y x)]
  simp_rw [local_frame_orthogonality]
  have h : (∏ k : Fin n, if i k=j k then (2:ℂ) else 0) =
      (∏ _ : Fin n, (2:ℂ)) * (∏ k, if i k=j k then (1:ℂ) else 0) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : i k=j k <;> simp [hk]
  rw [h,prod_delta]
  simp [Matrix.one_apply,Matrix.smul_apply]

theorem frame_choi (n : ℕ) :
    krausFrame n * (krausFrame n)ᴴ = (2:ℂ)^n • wernerHolevoChoi n := by
  classical
  ext x y
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,krausFrame,tensorSkew,
    star_prod,← Finset.prod_mul_distrib,wernerHolevoChoi,
    Matrix.smul_apply,smul_eq_mul]
  rw [sum_qutrit_prod (fun k z => localSkew z (a k) (i k) * star (localSkew z (b k) (j k)))]
  simp_rw [local_skew_choi]
  have hpow : (2:ℂ)^n = ∏ _ : Fin n, (2:ℂ) := by simp
  rw [hpow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  ring

set_option maxHeartbeats 3000000 in
theorem local_inverse_composition (a b u v : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, invKernel a b i j * fwdKernel i j u v) =
      if a=u ∧ b=v then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
    norm_num [fwdKernel,invKernel,Fin.sum_univ_three]

theorem tensor_inverse_composition {n : ℕ} (a b u v : Qutrits n) :
    (∑ p : Qutrits n × Qutrits n,
      tensorKernel invKernel a b p.1 p.2 * tensorKernel fwdKernel p.1 p.2 u v) =
      if (a,b)=(u,v) then 1 else 0 := by
  classical
  simp only [tensorKernel,← Finset.prod_mul_distrib]
  rw [sum_qutrit_pair_prod (fun k i j => invKernel (a k) (b k) i j * fwdKernel i j (u k) (v k))]
  simp_rw [local_inverse_composition]
  exact prod_delta_pair (a,b) (u,v)

#print axioms tensor_skew_gram
#print axioms frame_gram
#print axioms frame_choi
#print axioms tensor_inverse_composition

end
end PC870Development

end PC870ModuleTensorAlgebra

section PC870ModuleChoiLeakage

open scoped BigOperators Matrix ComplexOrder
open PC000870 PhysicsCommons.PC000870.TraceEstimate

namespace PC870Development
noncomputable section

def frameProjection (n : ℕ) : ChoiMatrix n :=
  ((2:ℂ)^n)⁻¹ • (krausFrame n * (krausFrame n)ᴴ)

theorem frameProjection_eq (n : ℕ) :
    frameProjection n = wernerHolevoChoi n := by
  rw [frameProjection,frame_choi,smul_smul,inv_mul_cancel₀ (by positivity : (2:ℂ)^n ≠ 0),one_smul]

theorem choi_hermitian (n : ℕ) : (wernerHolevoChoi n).IsHermitian := by
  rw [← frameProjection_eq]
  change (frameProjection n)ᴴ = frameProjection n
  simp [frameProjection,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Complex.star_def]

theorem choi_idempotent (n : ℕ) : wernerHolevoChoi n * wernerHolevoChoi n = wernerHolevoChoi n := by
  rw [← frameProjection_eq]
  let C := krausFrame n
  let t : ℂ := (2:ℂ)^n
  have ht : t ≠ 0 := by dsimp [t]; positivity
  change (t⁻¹ • (C*Cᴴ)) * (t⁻¹ • (C*Cᴴ)) = t⁻¹ • (C*Cᴴ)
  have hg : Cᴴ*C = t • 1 := frame_gram n
  have he : (C*Cᴴ)*(C*Cᴴ) = t • (C*Cᴴ) := by
    calc
      _ = C*(Cᴴ*C)*Cᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  rw [Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul]
  rw [show t⁻¹*t⁻¹*t=t⁻¹ by rw [mul_assoc,inv_mul_cancel₀ ht,mul_one]]

theorem projection_psd {a : Type*} [Fintype a] [DecidableEq a]
    (P : Matrix a a ℂ) (hP : P.IsHermitian) (hP2 : P*P=P) :
    P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hP.eq,hP2] at h

theorem complement_projection_psd {a : Type*} [Fintype a] [DecidableEq a]
    (P : Matrix a a ℂ) (hP : P.IsHermitian) (hP2 : P*P=P) :
    (1-P).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hP.eq,
    Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,hP2,sub_self,sub_zero] at h
  exact h

abbrev Dilation (n r s : ℕ) := Matrix (Qutrits n × Fin s) (Qutrits n × Fin r) ℂ
abbrev Vectorized (n r s : ℕ) := Matrix (Qutrits n × Qutrits n) (Fin s × Fin r) ℂ

def vectorize {n r s : ℕ} (V : Dilation n r s) : Vectorized n r s :=
  fun x y => V (x.2,y.1) (x.1,y.2)

def unvectorize {n r s : ℕ} (W : Vectorized n r s) : Dilation n r s :=
  fun x y => W (y.1,x.1) (x.2,y.2)

@[simp] theorem vectorize_unvectorize {n r s : ℕ} (W : Vectorized n r s) :
    vectorize (unvectorize W) = W := by ext x y; rfl

@[simp] theorem unvectorize_vectorize {n r s : ℕ} (V : Dilation n r s) :
    unvectorize (vectorize V) = V := by ext x y; rfl

@[simp] theorem vectorize_sub {n r s : ℕ} (V W : Dilation n r s) :
    vectorize (V-W) = vectorize V-vectorize W := by rfl

def projectedDilation {n r s : ℕ} (V : Dilation n r s) : Dilation n r s :=
  unvectorize (wernerHolevoChoi n * vectorize V)

def residual {n r s : ℕ} (V : Dilation n r s) : Dilation n r s :=
  V-projectedDilation V

theorem vectorize_residual {n r s : ℕ} (V : Dilation n r s) :
    vectorize (residual V) = (1-wernerHolevoChoi n)*vectorize V := by
  simp [residual,projectedDilation,Matrix.sub_mul]

private theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  change Complex.reLm (∑ i ∈ s, f i) = ∑ i ∈ s, Complex.reLm (f i)
  exact map_sum Complex.reLm f s

theorem trR_gram {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    (X : Matrix b a ℂ) :
    trR (Xᴴ*X) = ∑ i : b, ∑ j : a, Complex.normSq (X i j) := by
  have he (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  simp only [trR,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    re_sum,starRingEnd_apply,he]
  exact Finset.sum_comm

theorem vectorize_gram_trace {n r s : ℕ} (V : Dilation n r s) :
    trR ((vectorize V)ᴴ * vectorize V) = trR (Vᴴ*V) := by
  rw [trR_gram,trR_gram]
  simp only [Fintype.sum_prod_type,vectorize]
  -- Reorder the four independently summed indices.
  calc
    _ = ∑ a : Qutrits n, ∑ i : Qutrits n, ∑ t : Fin s, ∑ u : Fin r,
        Complex.normSq (V (a,t) (i,u)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

theorem dilationChoi_gram {n r s : ℕ} (V : Dilation n r s) :
    dilationChoi V = ((r:ℝ)⁻¹) • (vectorize V * (vectorize V)ᴴ) := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  simp [dilationChoi,vectorize,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.smul_apply,Complex.real_smul]

def maxEnt (n : ℕ) : Qutrits n × Qutrits n → ℂ :=
  fun p => if p.1=p.2 then (((Real.sqrt ((3:ℝ)^n))⁻¹ : ℝ):ℂ) else 0

theorem card_qutrits (n : ℕ) : Fintype.card (Qutrits n) = 3^n := by
  simp [Qutrits,Fintype.card_fun]

theorem maxEnt_norm (n : ℕ) :
    (∑ x, Complex.normSq (maxEnt n x)) = 1 := by
  classical
  have hd : 0 < (3:ℝ)^n := by positivity
  have hs : (Real.sqrt ((3:ℝ)^n))^2 = (3:ℝ)^n := Real.sq_sqrt hd.le
  have hinner (x : Qutrits n) :
      (∑ y : Qutrits n, Complex.normSq (maxEnt n (x,y))) =
        ((Real.sqrt ((3:ℝ)^n))⁻¹)^2 := by
    rw [Finset.sum_eq_single x]
    · simp [maxEnt,Complex.normSq_ofReal,pow_two] <;> rw [← pow_two,inv_pow,hs]
    · intro y _ hy
      simp [maxEnt,Ne.symm hy]
    · simp
  rw [Fintype.sum_prod_type]
  simp only [hinner,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    card_qutrits,Nat.cast_pow,Nat.cast_ofNat]
  rw [inv_pow,hs,mul_inv_cancel₀ (ne_of_gt hd)]

theorem maxEnt_output {n : ℕ} (J : ChoiMatrix n) :
    outputWithReference J (maxEnt n) = (((3:ℝ)^n)⁻¹) • J := by
  classical
  have hd : 0 < (3:ℝ)^n := by positivity
  have hs : (Real.sqrt ((3:ℝ)^n))^2 = (3:ℝ)^n := Real.sq_sqrt hd.le
  ext x y
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  change (∑ i : Qutrits n, ∑ j : Qutrits n,
    maxEnt n (x,i) * star (maxEnt n (y,j)) * J (i,a) (j,b)) =
      (((3:ℝ)^n)⁻¹ : ℝ) • J (x,a) (y,b)
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · have he : ((Real.sqrt ((3:ℝ)^n))⁻¹)*((Real.sqrt ((3:ℝ)^n))⁻¹) =
          ((3:ℝ)^n)⁻¹ := by rw [← pow_two,inv_pow,hs]
      simp only [maxEnt,if_true,Complex.star_def,Complex.conj_ofReal,Complex.real_smul]
      rw [← Complex.ofReal_mul,he]
    · intro j _ hj
      simp [maxEnt,Ne.symm hj]
    · simp
  · intro i _ hi
    simp [maxEnt,Ne.symm hi]
  · simp

set_option maxHeartbeats 2000000 in
theorem leakage_bound {n r s : ℕ} (V : Dilation n r s) (hr : 0 < r)
    (ε : ℝ) (hε : diamondErrorAtMost (dilationChoi V) (wernerHolevoChoi n) ε) :
    trR ((residual V)ᴴ*residual V) ≤ ((3:ℝ)^n)*(r:ℝ)*ε/2 := by
  classical
  let P := wernerHolevoChoi n
  let E := 1-P
  let W := vectorize V
  let Y := E*W
  let δ := trR ((residual V)ᴴ*residual V)
  have hP : P.IsHermitian := choi_hermitian n
  have hP2 : P*P=P := choi_idempotent n
  have hE : E.PosSemidef := complement_projection_psd P hP hP2
  have hE' : (1-E).PosSemidef := by
    have he : 1-E=P := by dsimp [E]; abel
    rw [he]
    exact projection_psd P hP hP2
  have hEherm : Eᴴ=E := hE.isHermitian.eq
  have hE2 : E*E=E := by
    dsimp [E]
    calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = _ := by rw [hP2]; abel
  have hEP : E*P=0 := by dsimp [E]; simp [Matrix.sub_mul,hP2]
  have hδ : trR (Yᴴ*Y)=δ := by
    change trR ((E*W)ᴴ*(E*W)) = _
    change _ = trR ((residual V)ᴴ*residual V)
    rw [← vectorize_residual,vectorize_gram_trace]
  have hδpos : 0 ≤ δ := by
    exact trR_psd_nonneg _ (Matrix.posSemidef_conjTranspose_mul_self (residual V))
  have htrace : trR (E*(dilationChoi V-P)) = (r:ℝ)⁻¹ * δ := by
    rw [dilationChoi_gram,Matrix.mul_sub,hEP,sub_zero,Matrix.mul_smul,trR_smul]
    congr 1
    calc
      _ = trR ((E*W)*Wᴴ) := by rw [Matrix.mul_assoc]
      _ = trR (Wᴴ*(E*W)) := trR_mul_comm _ _
      _ = trR (Yᴴ*Y) := by
        dsimp [Y]
        rw [Matrix.conjTranspose_mul,hEherm]
        congr 1
        calc
          _ = Wᴴ*((E*E)*W) := by rw [hE2]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = δ := hδ
  have h := hε (maxEnt n) (maxEnt_norm n) E hE hE'
  change 2 * |trR (E * outputWithReference (dilationChoi V-P) (maxEnt n))| ≤ ε at h
  rw [maxEnt_output,Matrix.mul_smul,trR_smul,htrace] at h
  have hd : 0 < (3:ℝ)^n := by positivity
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [abs_of_nonneg (by positivity)] at h
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ (3:ℝ)^n*(r:ℝ)/2 by positivity)
  have he : (3:ℝ)^n*(r:ℝ)/2 *
      (2 * (((3:ℝ)^n)⁻¹ * ((r:ℝ)⁻¹ * δ))) = δ := by
    field_simp [ne_of_gt hd,ne_of_gt hr']
  rw [he] at h₁
  linarith

#print axioms choi_idempotent
#print axioms maxEnt_norm
#print axioms maxEnt_output
#print axioms leakage_bound

end
end PC870Development

end PC870ModuleChoiLeakage

section PC870ModuleTensorMaps

open scoped BigOperators Matrix ComplexOrder
open PC000870 PhysicsCommons.PC000870.TraceEstimate

namespace PC870Development
noncomputable section

abbrev SystemBath (n : ℕ) (a : Type*) := Matrix (Qutrits n × a) (Qutrits n × a) ℂ

def applyTensor {n : ℕ} {a : Type*}
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) (X : SystemBath n a) :
    SystemBath n a :=
  fun x y => ∑ p : Qutrits n × Qutrits n,
    tensorKernel f x.1 y.1 p.1 p.2 * X (p.1,x.2) (p.2,y.2)

theorem applyTensor_inverse_forward {n : ℕ} {a : Type*} (X : SystemBath n a) :
    applyTensor invKernel (applyTensor fwdKernel X) = X := by
  classical
  ext x y
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  simp only [applyTensor,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,tensor_inverse_composition]
  simp

theorem local_fwd_trace_symmetry (a b i j : Fin 3) :
    fwdKernel a b i j = fwdKernel j i b a := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [fwdKernel]

theorem local_inv_trace_symmetry (a b i j : Fin 3) :
    invKernel a b i j = invKernel j i b a := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [invKernel]

theorem tensor_trace_symmetry {n : ℕ}
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)
    (hf : ∀ a b i j, f a b i j = f j i b a)
    (a b i j : Qutrits n) :
    tensorKernel f a b i j = tensorKernel f j i b a := by
  unfold tensorKernel
  apply Finset.prod_congr rfl
  intro k _
  exact hf _ _ _ _

theorem trace_applyTensor {n : ℕ} {a : Type*} [Fintype a]
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)
    (hf : ∀ i j k l, f i j k l = f l k j i)
    (X Y : SystemBath n a) :
    (applyTensor f X * Y).trace = (X * applyTensor f Y).trace := by
  classical
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,applyTensor,
    Finset.sum_mul,Finset.mul_sum]
  -- The two sides differ only by an exchange of the system-index pairs.
  let g (i j k l : Qutrits n) (u v : a) :=
    tensorKernel f i j k l * X (k,u) (l,v) * Y (j,v) (i,u)
  change (∑ i, ∑ u, ∑ j, ∑ v, ∑ k, ∑ l, g i j k l u v) =
    ∑ k, ∑ u, ∑ l, ∑ v, ∑ j, ∑ i,
      X (k,u) (l,v) * (tensorKernel f l k j i * Y (j,v) (i,u))
  have he (i j k l : Qutrits n) (u v : a) :
      X (k,u) (l,v) * (tensorKernel f l k j i * Y (j,v) (i,u)) =
        g i j k l u v := by
    dsimp [g]
    rw [tensor_trace_symmetry f hf l k j i]
    ring
  simp_rw [he]
  let I := Qutrits n × a
  let J := Qutrits n × Qutrits n
  let e : I × (I × J) ≃ I × (I × J) :=
    { toFun := fun p => ((p.2.2.1,p.1.2), (p.2.2.2,p.2.1.2), (p.2.1.1,p.1.1))
      invFun := fun p => ((p.2.2.2,p.1.2), (p.2.2.1,p.2.1.2), (p.1.1,p.2.1.1))
      left_inv := by rintro ⟨⟨i,u⟩,⟨⟨j,v⟩,⟨k,l⟩⟩⟩; rfl
      right_inv := by rintro ⟨⟨i,u⟩,⟨⟨j,v⟩,⟨k,l⟩⟩⟩; rfl }
  have hsum := Fintype.sum_equiv e
    (fun p : I × (I × J) => g p.1.1 p.2.1.1 p.2.2.1 p.2.2.2 p.1.2 p.2.1.2)
    (fun p : I × (I × J) => g p.2.2.2 p.2.2.1 p.1.1 p.2.1.1 p.1.2 p.2.1.2)
    (by rintro ⟨⟨i,u⟩,⟨⟨j,v⟩,⟨k,l⟩⟩⟩; rfl)
  simpa only [I,J,Fintype.sum_prod_type] using hsum

set_option maxHeartbeats 3000000 in
theorem local_inv_unital (i j : Fin 3) :
    (∑ a : Fin 3, invKernel i j a a) = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [invKernel,Fin.sum_univ_three]

theorem invTensor_one {n : ℕ} {a : Type*} [DecidableEq a] :
    applyTensor (n:=n) invKernel (1 : SystemBath n a) = 1 := by
  classical
  ext x y
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  by_cases h : u=v
  · subst v
    simp only [applyTensor,Matrix.one_apply,Fintype.sum_prod_type,Prod.mk.injEq,and_true,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have hinner (x : Qutrits n) :
        (∑ y : Qutrits n, if x=y then tensorKernel invKernel i j x y else 0) =
          tensorKernel invKernel i j x x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    change (∑ x : Qutrits n, ∑ y : Qutrits n,
      if x=y then tensorKernel invKernel i j x y else 0) = _
    simp_rw [hinner]
    simp only [tensorKernel]
    rw [sum_qutrit_prod (fun k z => invKernel (i k) (j k) z z)]
    simp_rw [local_inv_unital]
    exact prod_delta i j
  · simp [applyTensor,Matrix.one_apply,Prod.mk.injEq,h]

theorem trace_invTensor {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (X : SystemBath n a) :
    (applyTensor invKernel X).trace = X.trace := by
  have h := trace_applyTensor invKernel local_inv_trace_symmetry X (1 : SystemBath n a)
  simpa [invTensor_one] using h

def frameCoefficients {n r s : ℕ} (V : Dilation n r s) :
    Matrix (Fin s) (Qutrits n × Fin r) ℂ :=
  fun t x => ((2:ℂ)^n)⁻¹ * ((krausFrame n)ᴴ*vectorize V) x.1 (t,x.2)

theorem projected_entry {n r s : ℕ} (V : Dilation n r s)
    (a i : Qutrits n) (t : Fin s) (u : Fin r) :
    projectedDilation V (a,t) (i,u) =
      ∑ k : Qutrits n, tensorSkew k a i * frameCoefficients V t (k,u) := by
  rw [projectedDilation,← frameProjection_eq]
  change (frameProjection n * vectorize V) (i,a) (t,u) = _
  unfold frameProjection
  rw [Matrix.smul_mul,Matrix.mul_assoc]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,krausFrame,frameCoefficients]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

set_option maxHeartbeats 3000000 in
theorem projected_gram {n r s : ℕ} (V : Dilation n r s) :
    (projectedDilation V)ᴴ * projectedDilation V =
      (2:ℂ)^n • applyTensor fwdKernel ((frameCoefficients V)ᴴ*frameCoefficients V) := by
  classical
  ext x y
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  let B := frameCoefficients V
  let K := tensorSkew (n:=n)
  have he (p q : Qutrits n) :
      (∑ a : Qutrits n, star (K p a i) * K q a j) =
        (2:ℂ)^n * tensorKernel fwdKernel i j p q := by
    have h := tensor_skew_gram p q i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at h
    rw [h,tensorKernel,Finset.prod_mul_distrib]
    simp
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.smul_apply,smul_eq_mul,applyTensor,projected_entry,star_sum,star_mul,
    Finset.sum_mul,Finset.mul_sum]
  let f (a : Qutrits n) (t : Fin s) (p q : Qutrits n) :=
    star (K p a i) * K q a j * (star (B t (p,u)) * B t (q,v))
  change (∑ a : Qutrits n, ∑ t : Fin s, ∑ q : Qutrits n, ∑ p : Qutrits n,
      (star (B t (p,u)) * star (K p a i)) * (K q a j * B t (q,v))) =
    ∑ p : Qutrits n, ∑ q : Qutrits n, ∑ t : Fin s,
      (2:ℂ)^n * (tensorKernel fwdKernel i j p q * (star (B t (p,u))*B t (q,v)))
  calc
    _ = ∑ a : Qutrits n, ∑ t : Fin s, ∑ q : Qutrits n, ∑ p : Qutrits n, f a t p q := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro p _
      dsimp [f]; ring
    _ = ∑ p : Qutrits n, ∑ q : Qutrits n, ∑ a : Qutrits n, ∑ t : Fin s, f a t p q := by
      calc
        _ = ∑ x : Qutrits n × Fin s, ∑ y : Qutrits n × Qutrits n,
              f x.1 x.2 y.2 y.1 := by simp only [Fintype.sum_prod_type]
        _ = ∑ y : Qutrits n × Qutrits n, ∑ x : Qutrits n × Fin s,
              f x.1 x.2 y.2 y.1 := Finset.sum_comm
        _ = ∑ q : Qutrits n, ∑ p : Qutrits n, ∑ a : Qutrits n, ∑ t : Fin s, f a t p q := by
              simp only [Fintype.sum_prod_type]
        _ = _ := Finset.sum_comm
    _ = ∑ p : Qutrits n, ∑ q : Qutrits n,
        (∑ a : Qutrits n, star (K p a i)*K q a j) *
        (∑ t : Fin s, star (B t (p,u))*B t (q,v)) := by
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
    _ = _ := by simp only [he,Finset.mul_sum,mul_assoc]

#print axioms applyTensor_inverse_forward
#print axioms trace_applyTensor
#print axioms trace_invTensor
#print axioms projected_gram

end
end PC870Development

end PC870ModuleTensorMaps

section PC870ModuleOrderBounds

open scoped BigOperators Matrix ComplexOrder
open PC000870 PhysicsCommons.PC000870.TraceEstimate

namespace PC870Development
noncomputable section

abbrev LocalLabel := Fin 3 × Fin 3
abbrev Labels (n : ℕ) := Fin n → LocalLabel

def localWeight (l : LocalLabel) : ℝ :=
  if l.1=0 then 3/2 else if l.1=1 then -1/2 else -1

def localOp (l : LocalLabel) (a b : Fin 3) : ℂ :=
  if l.1=0 then localSkew l.2 a b
  else if l.1=1 then (Int.natAbs (alt3 l.2 a b) : ℂ)
  else if a=l.2 ∧ b=l.2 then 1 else 0

set_option maxHeartbeats 3000000 in
theorem local_signed_cp (a b i j : Fin 3) :
    (∑ l : LocalLabel, (localWeight l:ℂ)*localOp l a i*star (localOp l b j)) =
      invKernel a b i j := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [localWeight,localOp,localSkew,alt3,invKernel,Fintype.sum_prod_type,
      Fin.sum_univ_three,Complex.star_def]

set_option maxHeartbeats 3000000 in
theorem local_absolute_cp (a b : Fin 3) :
    (∑ l : LocalLabel, ∑ i : Fin 3,
      ((|localWeight l|:ℝ):ℂ)*localOp l a i*star (localOp l b i)) =
      if a=b then 5 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [localWeight,localOp,localSkew,alt3,Fintype.sum_prod_type,
      Fin.sum_univ_three,Complex.star_def,abs_of_nonneg,abs_of_nonpos]

def tensorWeight {n : ℕ} (z : Labels n) : ℝ :=
  ∏ k, localWeight (z k)

def tensorOp {n : ℕ} (z : Labels n) (a b : Qutrits n) : ℂ :=
  ∏ k, localOp (z k) (a k) (b k)

def liftedOp {n : ℕ} {a : Type*} [DecidableEq a] (z : Labels n) :
    SystemBath n a :=
  fun x y => if x.2=y.2 then tensorOp z x.1 y.1 else 0

private theorem abs_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.prod_insert hi,abs_mul,ih]

theorem tensor_signed_cp {n : ℕ} (a b i j : Qutrits n) :
    (∑ z : Labels n, (tensorWeight z:ℂ)*tensorOp z a i*star (tensorOp z b j)) =
      tensorKernel invKernel a b i j := by
  simp only [tensorWeight,tensorOp,tensorKernel,Complex.ofReal_prod,star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (z : LocalLabel) =>
    (localWeight z:ℂ)*localOp z (a k) (i k)*star (localOp z (b k) (j k)))]
  simp_rw [local_signed_cp]

theorem tensor_absolute_cp {n : ℕ} (a b : Qutrits n) :
    (∑ z : Labels n, ∑ i : Qutrits n,
      ((|tensorWeight z|:ℝ):ℂ)*tensorOp z a i*star (tensorOp z b i)) =
      (5:ℂ)^n*(if a=b then 1 else 0) := by
  simp only [tensorWeight,tensorOp,abs_finset_prod,Complex.ofReal_prod,star_prod,
    ← Finset.prod_mul_distrib]
  have hi (z : Labels n) :
      (∑ i : Qutrits n, ∏ k, ((|localWeight (z k)|:ℝ):ℂ) *
        localOp (z k) (a k) (i k) * star (localOp (z k) (b k) (i k))) =
      ∏ k, ∑ t : Fin 3, ((|localWeight (z k)|:ℝ):ℂ) *
        localOp (z k) (a k) t * star (localOp (z k) (b k) t) :=
    sum_qutrit_prod (fun k t => ((|localWeight (z k)|:ℝ):ℂ) *
        localOp (z k) (a k) t * star (localOp (z k) (b k) t))
  simp_rw [hi]
  rw [← Fintype.prod_sum (fun k (z : LocalLabel) => ∑ t : Fin 3,
    ((|localWeight z|:ℝ):ℂ)*localOp z (a k) t*star (localOp z (b k) t))]
  simp_rw [local_absolute_cp]
  have h : (∏ k : Fin n, if a k=b k then (5:ℂ) else 0) =
      (∏ _ : Fin n, (5:ℂ))*(∏ k, if a k=b k then (1:ℂ) else 0) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : a k=b k <;> simp [hk]
  rw [h,prod_delta]
  simp

theorem liftedOp_congruence_entry {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (X : SystemBath n a) (z : Labels n) (i j : Qutrits n) (u v : a) :
    ((liftedOp z : SystemBath n a) * X * (liftedOp z : SystemBath n a)ᴴ) (i,u) (j,v) =
      ∑ p : Qutrits n × Qutrits n,
        tensorOp z i p.1 * X (p.1,u) (p.2,v) * star (tensorOp z j p.2) := by
  classical
  let L : SystemBath n a := liftedOp z
  change (L*X*Lᴴ) (i,u) (j,v) = _
  have hleft (k : Qutrits n) (w : a) :
      (L*X) (i,u) (k,w) = ∑ p : Qutrits n, tensorOp z i p * X (p,u) (k,w) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single u]
    · simp [L,liftedOp]
    · intro t _ ht
      simp [L,liftedOp,Ne.symm ht]
    · simp
  have hright (k : Qutrits n) :
      (∑ w : a, (L*X) (i,u) (k,w)*star (L (j,v) (k,w))) =
        (∑ p : Qutrits n, tensorOp z i p * X (p,u) (k,v)) * star (tensorOp z j k) := by
    rw [Finset.sum_eq_single v]
    · rw [hleft]
      simp [L,liftedOp]
    · intro w _ hw
      simp [L,liftedOp,Ne.symm hw]
    · simp
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply]
  simp_rw [hright,Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

set_option maxHeartbeats 2000000 in
theorem invTensor_signed_congruence {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (X : SystemBath n a) :
    applyTensor invKernel X = ∑ z : Labels n, tensorWeight z •
      (liftedOp z * X * (liftedOp z)ᴴ) := by
  classical
  ext x y
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  simp only [applyTensor,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    liftedOp_congruence_entry,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = (∑ z : Labels n, (tensorWeight z:ℂ)*tensorOp z i p.1 *
      star (tensorOp z j p.2))*X (p.1,u) (p.2,v) := by rw [tensor_signed_cp]
    _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z _
        ring

theorem absolute_congruence_one {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a] :
    (∑ z : Labels n, |tensorWeight z| •
      ((liftedOp z : SystemBath n a)*(liftedOp z)ᴴ)) = (5:ℝ)^n • 1 := by
  classical
  ext x y
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,liftedOp,Fintype.sum_prod_type]
  by_cases h : u=v
  · subst v
    simp only [apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum,Matrix.one_apply,Prod.mk.injEq,and_true]
    have he : (∑ z : Labels n, ∑ k : Qutrits n,
        ((|tensorWeight z|:ℝ):ℂ)*(tensorOp z i k*star (tensorOp z j k))) =
        (5:ℂ)^n*(if i=j then 1 else 0) := by
      simpa only [mul_assoc] using tensor_absolute_cp i j
    rw [he]
    simp
  · simp [h,Ne.symm h,Matrix.one_apply,Prod.mk.injEq,apply_ite star]

theorem invTensor_order {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (Q : SystemBath n a) (hQ : Q.PosSemidef) (hQc : (1-Q).PosSemidef) :
    ((5:ℝ)^n • (1 : SystemBath n a) + applyTensor invKernel Q).PosSemidef ∧
      ((5:ℝ)^n • (1 : SystemBath n a) - applyTensor invKernel Q).PosSemidef := by
  classical
  have h (z : Labels n) (k : ℝ) (hk : 0 ≤ |tensorWeight z| + k) :
      (|tensorWeight z| • ((liftedOp z : SystemBath n a)*(liftedOp z)ᴴ) +
        k • (liftedOp z*Q*(liftedOp z)ᴴ)).PosSemidef := by
    let L : SystemBath n a := liftedOp z
    have h₁ := (hQ.mul_mul_conjTranspose_same L).smul hk
    have h₂ := (hQc.mul_mul_conjTranspose_same L).smul (abs_nonneg (tensorWeight z))
    have h₃ := h₁.add h₂
    convert h₃ using 1
    simp only [L,Matrix.mul_sub,Matrix.sub_mul,mul_one,add_smul,smul_sub]
    abel
  constructor
  · rw [← absolute_congruence_one,invTensor_signed_congruence,← Finset.sum_add_distrib]
    exact Matrix.posSemidef_sum _ (fun z _ => h z (tensorWeight z) (by linarith [neg_abs_le (tensorWeight z)]))
  · rw [← absolute_congruence_one,invTensor_signed_congruence,← Finset.sum_sub_distrib]
    apply Matrix.posSemidef_sum
    intro z _
    simpa only [sub_eq_add_neg,neg_smul] using h z (-tensorWeight z)
      (by linarith [le_abs_self (tensorWeight z)])

#print axioms local_signed_cp
#print axioms local_absolute_cp
#print axioms invTensor_signed_congruence
#print axioms absolute_congruence_one
#print axioms invTensor_order

end
end PC870Development

end PC870ModuleOrderBounds

section PC870ModuleFinalProof

open scoped BigOperators Matrix ComplexOrder
open PC000870 PhysicsCommons.PC000870 PhysicsCommons.PC000870.TraceEstimate

namespace PC870Development
noncomputable section

section Weighted
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]

theorem weighted_cross_minus (T : Matrix a a ℂ) (hT : T.PosSemidef)
    (V D : Matrix b a ℂ) (hV : Vᴴ*V=1) (t : ℝ) :
    0 ≤ t^2*trR T - 2*t*trR (T*(Vᴴ*D)) + trR (T*(Dᴴ*D)) := by
  have h := trR_weighted_nonneg T hT (t • V-D)
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trR_sub,trR_smul,hV,mul_one] at h
  rw [trR_cross T hT.isHermitian D V] at h
  nlinarith

theorem weighted_cross_plus (T : Matrix a a ℂ) (hT : T.PosSemidef)
    (V D : Matrix b a ℂ) (hV : Vᴴ*V=1) (t : ℝ) :
    0 ≤ t^2*trR T + 2*t*trR (T*(Vᴴ*D)) + trR (T*(Dᴴ*D)) := by
  have h := trR_weighted_nonneg T hT (t • V+D)
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trR_add,trR_smul,hV,mul_one] at h
  rw [trR_cross T hT.isHermitian D V] at h
  nlinarith

theorem rank_trace_estimate (V A : Matrix b a ℂ) (H : Matrix a a ℂ)
    (c q : ℝ) (hc : 0 < c) (hV : Vᴴ*V=1)
    (hH : H.IsHermitian) (htr : trR H=q) (hzero : trR (H*(Aᴴ*A))=0)
    (hp : (c • 1+H).PosSemidef) (hm : (c • 1-H).PosSemidef) :
    q ≤ (Fintype.card a:ℝ)/4+(4*c^2+c)*trR ((V-A)ᴴ*(V-A)) := by
  let D := V-A
  let δ := trR (Dᴴ*D)
  let x := trR (H*(Vᴴ*D))
  let y := trR (H*(Dᴴ*D))
  let t := 1/(4*c)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 4*c*t=1 := by dsimp [t]; field_simp [ne_of_gt hc]
  have hA : A=V-D := by dsimp [D]; abel
  have hidentity : q=2*x-y := by
    have h := hzero
    rw [hA] at h
    simp only [Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,
      trR_sub,hV,mul_one,trR_cross H hH D V,htr] at h
    change q=2*trR (H*(Vᴴ*D))-trR (H*(Dᴴ*D))
    linarith
  have hplus := weighted_cross_minus (c • 1+H) hp V D hV t
  have hminus := weighted_cross_plus (c • 1-H) hm V D hV t
  simp only [trR_add,trR_sub,trR_smul,trR_one,Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul,one_mul] at hplus hminus
  change 0 ≤ t^2*(c*(Fintype.card a:ℝ)+trR H) -
    2*t*(c*trR (Vᴴ*D)+x) + (c*δ+y) at hplus
  change 0 ≤ t^2*(c*(Fintype.card a:ℝ)-trR H) +
    2*t*(c*trR (Vᴴ*D)-x) + (c*δ-y) at hminus
  have hcross : 4*t*x ≤ 2*c*t^2*(Fintype.card a:ℝ)+2*c*δ := by
    linarith [hplus,hminus]
  have hcross' : 2*x ≤ (Fintype.card a:ℝ)/4+4*c^2*δ := by
    have h := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 2*c by positivity)
    have he₁ : 2*c*(4*t*x)=2*x := by linear_combination 2*x*ht'
    have he₂ : 2*c*(2*c*t^2*(Fintype.card a:ℝ)+2*c*δ) =
        (Fintype.card a:ℝ)/4+4*c^2*δ := by
      dsimp [t]
      field_simp [ne_of_gt hc]
      <;> ring
    rw [he₁,he₂] at h
    exact h
  have hy : -c*δ ≤ y := by
    have h := trR_weighted_nonneg (c • 1+H) hp D
    rw [Matrix.add_mul,Matrix.smul_mul,one_mul,trR_add,trR_smul] at h
    change 0 ≤ c*δ+y at h
    linarith
  change q ≤ (Fintype.card a:ℝ)/4+(4*c^2+c)*δ
  linarith [hidentity,hcross',hy]

end Weighted

set_option maxHeartbeats 3000000 in
theorem defect_bound {n r s : ℕ} (V : Dilation n r s) (hV : Vᴴ*V=1)
    (hs : s ≤ 3^n*r) :
    ((3:ℝ)^n)*(r:ℝ)-(s:ℝ) ≤ ((3:ℝ)^n)*(r:ℝ)/4 +
      (4*((5:ℝ)^n)^2+(5:ℝ)^n)*trR ((residual V)ᴴ*residual V) := by
  classical
  let B := frameCoefficients V
  let q := 3^n*r-s
  have hq : q + Fintype.card (Fin s) ≤ Fintype.card (Qutrits n × Fin r) := by
    rw [Fintype.card_prod,card_qutrits,Fintype.card_fin,Fintype.card_fin]
    dsimp [q]
    omega
  obtain ⟨Q,hQ,hQ2,hQt,hGQ⟩ := exists_kernel_projector B q hq
  let H := applyTensor invKernel Q
  let c : ℝ := 5^n
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨hplus,hminus⟩ := invTensor_order Q (projection_psd Q hQ hQ2)
    (complement_projection_psd Q hQ hQ2)
  have hH : H.IsHermitian := by
    have h := hplus.isHermitian.eq
    change (c • 1+H)ᴴ = c • 1+H at h
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
      Matrix.conjTranspose_one] at h
    exact add_left_cancel h
  have htr : trR H=(q:ℝ) := by
    unfold trR H
    rw [trace_invTensor,hQt]
    simp
  have hzero : trR (H*((projectedDilation V)ᴴ*projectedDilation V))=0 := by
    rw [projected_gram,Matrix.mul_smul]
    unfold trR H
    rw [Matrix.trace_smul,trace_applyTensor invKernel local_inv_trace_symmetry,
      applyTensor_inverse_forward,Matrix.trace_mul_comm Q,hGQ]
    simp
  have h := rank_trace_estimate V (projectedDilation V) H c (q:ℝ)
    hc hV hH htr hzero hplus hminus
  have hcast : (q:ℝ) = (3:ℝ)^n*(r:ℝ)-(s:ℝ) := by
    dsimp [q]
    rw [Nat.cast_sub hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [hcast,Fintype.card_prod,card_qutrits,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] at h
  exact h

theorem registered_bound (n r s : ℕ) (hn : 0 < n) (hr : 0 < r)
    (V : Dilation n r s) (hV : Vᴴ*V=1) (ε : ℝ) (he : 0 ≤ ε)
    (he' : ε ≤ (1/16 : ℝ)/((3:ℝ)^n)^4)
    (hdiamond : diamondErrorAtMost (dilationChoi V) (wernerHolevoChoi n) ε) :
    (3:ℝ)^n/2 ≤ (s:ℝ)/(r:ℝ) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let d : ℝ := 3^n
  have hd : 0 < d := by dsimp [d]; positivity
  have hN : 0 ≤ d*(r:ℝ) := by positivity
  apply (le_div_iff₀ hr').2
  by_cases hs : s ≤ 3^n*r
  · have hb := defect_bound V hV hs
    have hδ := leakage_bound V hr ε hdiamond
    change d*(r:ℝ)-(s:ℝ) ≤ d*(r:ℝ)/4+
      (4*((5:ℝ)^n)^2+(5:ℝ)^n)*trR ((residual V)ᴴ*residual V) at hb
    change trR ((residual V)ᴴ*residual V) ≤ d*(r:ℝ)*ε/2 at hδ
    have hb1 : (5:ℝ)^n ≤ (9:ℝ)^n := by gcongr <;> norm_num
    have hb2 : (1:ℝ) ≤ (5:ℝ)^n := one_le_pow₀ (by norm_num)
    have hd2 : (9:ℝ)^n = d^2 := by dsimp [d]; rw [pow_two,← mul_pow]; norm_num
    have hcoef : 4*((5:ℝ)^n)^2+(5:ℝ)^n ≤ 5*d^4 := by
      rw [hd2] at hb1
      have hsq : ((5:ℝ)^n)^2 ≤ (d^2)^2 := by gcongr
      have hh : (5:ℝ)^n ≤ ((5:ℝ)^n)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (5:ℝ)^n by positivity) (sub_nonneg.mpr hb2)]
      nlinarith [hsq,hh]
    have hce : (4*((5:ℝ)^n)^2+(5:ℝ)^n)*ε ≤ 5/16 := by
      have hh := mul_le_mul_of_nonneg_right hcoef he
      change ε ≤ (1/16:ℝ)/d^4 at he'
      have hh' := (le_div_iff₀ (show 0 < d^4 by positivity)).mp he'
      nlinarith [hh,hh']
    have h₁ := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 4*((5:ℝ)^n)^2+(5:ℝ)^n by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hce (show 0 ≤ d*(r:ℝ)/2 by positivity)
    change d/2*(r:ℝ) ≤ (s:ℝ)
    nlinarith [hb,h₁,h₂,hN]
  · have h : d*(r:ℝ) ≤ (s:ℝ) := by
      dsimp [d]
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hs))
    change d/2*(r:ℝ) ≤ (s:ℝ)
    nlinarith [h,hN]

#print axioms defect_bound
#print axioms registered_bound

end
end PC870Development

open PC000870 in
open scoped Matrix in
theorem wernerHolevo_work_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n r s : ℕ), 0 < n → 0 < r → r ≤ s →
        ∀ (V : Matrix (Qutrits n × Fin s) (Qutrits n × Fin r) ℂ),
          Vᴴ * V = 1 →
          ∀ ε : ℝ, 0 ≤ ε → ε ≤ c / ((3 : ℝ) ^ n) ^ 4 →
            diamondErrorAtMost (dilationChoi V) (wernerHolevoChoi n) ε →
              (3 : ℝ) ^ n / 2 ≤ (s : ℝ) / (r : ℝ) := by
  refine ⟨1/16, by norm_num, ?_⟩
  intro n r s hn hr _ V hV ε he he' hdiamond
  exact PC870Development.registered_bound n r s hn hr V hV ε he he' hdiamond

#print axioms wernerHolevo_work_lower_bound

end PC870ModuleFinalProof

section PC870ModuleSharpBounds

open scoped BigOperators Matrix ComplexOrder
open PC000870 PhysicsCommons.PC000870.TraceEstimate

namespace PC870Development
noncomputable section

/-- The sharper order estimate uses the signed and absolute Kraus sums together. -/
theorem invTensor_order_sharp {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (Q : SystemBath n a) (hQ : Q.PosSemidef) (hQc : (1-Q).PosSemidef) :
    ((((5:ℝ)^n-1)/2) • (1 : SystemBath n a) + applyTensor invKernel Q).PosSemidef := by
  classical
  let L (z : Labels n) : SystemBath n a := liftedOp z
  let w (z : Labels n) : ℝ := tensorWeight z
  have hs : (∑ z : Labels n, w z • (L z*(L z)ᴴ)) = 1 := by
    have h := invTensor_signed_congruence (1 : SystemBath n a)
    rw [invTensor_one] at h
    simpa [L,w,Matrix.mul_one] using h.symm
  have ha : (∑ z : Labels n, |w z| • (L z*(L z)ᴴ)) = (5:ℝ)^n • 1 :=
    absolute_congruence_one
  have hneg : (∑ z : Labels n, ((|w z|-w z)/2) • (L z*(L z)ᴴ)) =
      (((5:ℝ)^n-1)/2) • (1 : SystemBath n a) := by
    calc
      _ = (1/2 : ℝ) • ((∑ z : Labels n, |w z| • (L z*(L z)ᴴ)) -
          (∑ z : Labels n, w z • (L z*(L z)ᴴ))) := by
        rw [← Finset.sum_sub_distrib,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [← sub_smul,smul_smul]
        congr 1
        ring
      _ = _ := by rw [ha,hs]; module
  rw [← hneg,invTensor_signed_congruence,← Finset.sum_add_distrib]
  apply Matrix.posSemidef_sum
  intro z _
  have h1 := (hQ.mul_mul_conjTranspose_same (L z)).smul
    (show 0 ≤ (|w z|+w z)/2 by linarith [neg_abs_le (w z)])
  have h2 := (hQc.mul_mul_conjTranspose_same (L z)).smul
    (show 0 ≤ (|w z|-w z)/2 by linarith [le_abs_self (w z)])
  have h := h1.add h2
  convert h using 1
  change ((|w z|-w z)/2) • (L z*(L z)ᴴ) + w z • (L z*Q*(L z)ᴴ) = _
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,smul_sub]
  module

/-- A tensor array keeps each pair of qutrit labels together. -/
abbrev PairArray (n : ℕ) := Fin n → LocalLabel

def arrayInverse {n : ℕ} (X : PairArray n → ℂ) (p : PairArray n) : ℂ :=
  ∑ q : PairArray n, (∏ k : Fin n, invKernel (p k).1 (p k).2 (q k).1 (q k).2) * X q

def localInverse (X : LocalLabel → ℂ) (p : LocalLabel) : ℂ :=
  ∑ q : LocalLabel, invKernel p.1 p.2 q.1 q.2 * X q

set_option maxHeartbeats 3000000 in
theorem localInverse_square (X : LocalLabel → ℂ) :
    (∑ p : LocalLabel, Complex.normSq (localInverse X p)) =
      4*(∑ p : LocalLabel, Complex.normSq (X p)) -
        Complex.normSq (X (0,0)+X (1,1)+X (2,2)) := by
  norm_num [localInverse,invKernel,Fintype.sum_prod_type,Fin.sum_univ_three,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem array_sum_cons {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : PairArray (n+1) → R) :
    (∑ p : PairArray (n+1), f p) =
      ∑ h : LocalLabel, ∑ t : PairArray n, f (Fin.cons h t) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => LocalLabel)
  have h := Fintype.sum_equiv e.symm f (fun p : LocalLabel × PairArray n => f (Fin.cons p.1 p.2))
    (fun p => congrArg f (e.apply_symm_apply p).symm)
  simpa only [Fintype.sum_prod_type] using h

theorem arrayInverse_cons {n : ℕ} (X : PairArray (n+1) → ℂ)
    (h : LocalLabel) (t : PairArray n) :
    arrayInverse X (Fin.cons h t) =
      localInverse (fun j => arrayInverse (fun w => X (Fin.cons j w)) t) h := by
  classical
  unfold arrayInverse localInverse
  rw [array_sum_cons]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem arrayInverse_square_bound (n : ℕ) (X : PairArray n → ℂ) :
    (∑ p : PairArray n, Complex.normSq (arrayInverse X p)) ≤
      (4:ℝ)^n*(∑ p : PairArray n, Complex.normSq (X p)) := by
  classical
  induction n with
  | zero =>
    let z : PairArray 0 := fun i => Fin.elim0 i
    letI : Unique (PairArray 0) := ⟨⟨z⟩,fun x => funext (fun i => Fin.elim0 i)⟩
    simp [arrayInverse,Fintype.sum_unique]
  | succ n ih =>
    rw [array_sum_cons (fun p => Complex.normSq (arrayInverse X p)),
      array_sum_cons (fun p => Complex.normSq (X p))]
    simp_rw [arrayInverse_cons]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ t : PairArray n, 4*(∑ j : LocalLabel,
          Complex.normSq (arrayInverse (fun w => X (Fin.cons j w)) t)) := by
        apply Finset.sum_le_sum
        intro t _
        rw [localInverse_square]
        linarith [Complex.normSq_nonneg (arrayInverse (fun w => X (Fin.cons (0,0) w)) t +
          arrayInverse (fun w => X (Fin.cons (1,1) w)) t +
          arrayInverse (fun w => X (Fin.cons (2,2) w)) t)]
      _ = 4*(∑ j : LocalLabel, ∑ t : PairArray n,
          Complex.normSq (arrayInverse (fun w => X (Fin.cons j w)) t)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ 4*(∑ j : LocalLabel, (4:ℝ)^n*(∑ t : PairArray n,
          Complex.normSq (X (Fin.cons j t)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum (fun j _ => ih (fun w => X (Fin.cons j w)))
      _ = _ := by rw [← Finset.mul_sum,pow_succ]; ring

def qutritPairEquiv (n : ℕ) : (Qutrits n × Qutrits n) ≃ PairArray n where
  toFun p k := (p.1 k,p.2 k)
  invFun p := (fun k => (p k).1,fun k => (p k).2)
  left_inv := by rintro ⟨i,j⟩; rfl
  right_inv := by intro p; funext k; rfl

theorem arrayInverse_entry {n : ℕ} {a : Type*} (X : SystemBath n a)
    (u v : a) (p : PairArray n) :
    applyTensor invKernel X ((qutritPairEquiv n).symm p |>.1,u)
      ((qutritPairEquiv n).symm p |>.2,v) =
      arrayInverse (fun q => X ((qutritPairEquiv n).symm q |>.1,u)
        ((qutritPairEquiv n).symm q |>.2,v)) p := by
  classical
  unfold applyTensor arrayInverse
  exact Fintype.sum_equiv (qutritPairEquiv n) _ _ (by intro q; rfl)

theorem sum_bath_array {R : Type*} [AddCommMonoid R] {n : ℕ} {a : Type*} [Fintype a]
    (f : (Qutrits n × a) → (Qutrits n × a) → R) :
    (∑ x : Qutrits n × a, ∑ y : Qutrits n × a, f x y) =
      ∑ u : a, ∑ v : a, ∑ p : PairArray n,
        f ((qutritPairEquiv n).symm p |>.1,u) ((qutritPairEquiv n).symm p |>.2,v) := by
  classical
  let e : ((Qutrits n × a) × (Qutrits n × a)) ≃ (a × (a × PairArray n)) :=
    { toFun := fun p => (p.1.2,p.2.2,qutritPairEquiv n (p.1.1,p.2.1))
      invFun := fun p => (((qutritPairEquiv n).symm p.2.2 |>.1,p.1),
        ((qutritPairEquiv n).symm p.2.2 |>.2,p.2.1))
      left_inv := by rintro ⟨⟨i,u⟩,⟨j,v⟩⟩; rfl
      right_inv := by rintro ⟨u,v,p⟩; rfl }
  have h := Fintype.sum_equiv e (fun p => f p.1 p.2)
    (fun p => f ((qutritPairEquiv n).symm p.2.2 |>.1,p.1)
      ((qutritPairEquiv n).symm p.2.2 |>.2,p.2.1)) (by intro p; rfl)
  simpa only [Fintype.sum_prod_type] using h

theorem invTensor_gram_bound {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
    (X : SystemBath n a) :
    trR ((applyTensor invKernel X)ᴴ*(applyTensor invKernel X)) ≤
      (4:ℝ)^n * trR (Xᴴ*X) := by
  rw [trR_gram,trR_gram,
    sum_bath_array (fun x y => Complex.normSq (applyTensor invKernel X x y)),
    sum_bath_array (fun x y => Complex.normSq (X x y))]
  simp_rw [arrayInverse_entry]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  rw [← Finset.mul_sum]
  exact arrayInverse_square_bound n _

#print axioms invTensor_order_sharp
#print axioms localInverse_square
#print axioms arrayInverse_square_bound
#print axioms invTensor_gram_bound

end
end PC870Development

end PC870ModuleSharpBounds

section PC870ModuleSharpFinal

open scoped BigOperators Matrix ComplexOrder
open PC000870 PhysicsCommons.PC000870 PhysicsCommons.PC000870.TraceEstimate

namespace PC870Development
noncomputable section

section Weighted
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]

theorem sharp_rank_trace (V A : Matrix b a ℂ) (H : Matrix a a ℂ)
    (q t c : ℝ) (ht : 0 < t) (hV : Vᴴ*V=1)
    (hH : H.IsHermitian) (htr : trR H=q)
    (hzero : trR (H*(Aᴴ*A))=0)
    (hnrm : trR (H*H) ≤ t*q) (hp : (c • 1+H).PosSemidef) :
    q ≤ (4*t+2*c)*trR ((V-A)ᴴ*(V-A)) := by
  let D := V-A
  let δ := trR (Dᴴ*D)
  let x := trR (H*(Vᴴ*D))
  let y := trR (H*(Dᴴ*D))
  have hA : A=V-D := by dsimp [D]; abel
  have hidentity : q=2*x-y := by
    have h := hzero
    rw [hA] at h
    simp only [Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,
      trR_sub,hV,mul_one,trR_cross H hH D V,htr] at h
    change q=2*trR (H*(Vᴴ*D))-trR (H*(Dᴴ*D))
    linarith
  have hy : -c*δ ≤ y := by
    have h := trR_weighted_nonneg (c • 1+H) hp D
    rw [Matrix.add_mul,Matrix.smul_mul,one_mul,trR_add,trR_smul] at h
    change 0 ≤ c*δ+y at h
    linarith
  have hnorm : (V*H)ᴴ*(V*H)=H*H := by
    rw [Matrix.conjTranspose_mul,hH.eq]
    calc
      _ = H*(Vᴴ*V)*H := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.mul_one]
  have hx : (V*H)ᴴ*D=H*(Vᴴ*D) := by
    rw [Matrix.conjTranspose_mul,hH.eq,Matrix.mul_assoc]
  have hx' : trR (Dᴴ*(V*H))=x := by
    calc
      _ = trR ((Dᴴ*(V*H))ᴴ) := (trR_adjoint _).symm
      _ = trR ((V*H)ᴴ*D) := by simp [Matrix.conjTranspose_mul]
      _ = _ := by rw [hx]
  let Z := V*H-(2*t) • D
  have hsq := trR_psd_nonneg (Zᴴ*Z) (Matrix.posSemidef_conjTranspose_mul_self Z)
  dsimp only [Z] at hsq
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trR_sub,trR_smul,hnorm,hx,hx'] at hsq
  have hsq' : 0 ≤ trR (H*H)-4*t*x+4*t^2*δ := by
    change 0 ≤ trR (H*H)-(2*t)*x-(2*t)*(x-(2*t)*δ) at hsq
    linarith
  exact rank_defect_scalar q δ t c x y (trR (H*H)) ht hidentity hnrm hy hsq'

end Weighted

set_option maxHeartbeats 3000000 in
theorem sharp_defect_bound {n r s : ℕ} (V : Dilation n r s) (hV : Vᴴ*V=1)
    (hs : s ≤ 3^n*r) :
    ((3:ℝ)^n)*(r:ℝ)-(s:ℝ) ≤ errorCoefficient n * trR ((residual V)ᴴ*residual V) := by
  classical
  let B := frameCoefficients V
  let q := 3^n*r-s
  have hq : q + Fintype.card (Fin s) ≤ Fintype.card (Qutrits n × Fin r) := by
    rw [Fintype.card_prod,card_qutrits,Fintype.card_fin,Fintype.card_fin]
    dsimp [q]
    omega
  obtain ⟨Q,hQ,hQ2,hQt,hGQ⟩ := exists_kernel_projector B q hq
  let H := applyTensor invKernel Q
  obtain ⟨hplus,hminus⟩ := invTensor_order Q (projection_psd Q hQ hQ2)
    (complement_projection_psd Q hQ hQ2)
  have hH : H.IsHermitian := by
    have h := hplus.isHermitian.eq
    change (((5:ℝ)^n) • 1+H)ᴴ = ((5:ℝ)^n) • 1+H at h
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
      Matrix.conjTranspose_one] at h
    exact add_left_cancel h
  have htr : trR H=(q:ℝ) := by
    unfold trR H
    rw [trace_invTensor,hQt]
    simp
  have hzero : trR (H*((projectedDilation V)ᴴ*projectedDilation V))=0 := by
    rw [projected_gram,Matrix.mul_smul]
    unfold trR H
    rw [Matrix.trace_smul,trace_applyTensor invKernel local_inv_trace_symmetry,
      applyTensor_inverse_forward,Matrix.trace_mul_comm Q,hGQ]
    simp
  have hnrm := invTensor_gram_bound Q
  change trR (Hᴴ*H) ≤ (4:ℝ)^n * trR (Qᴴ*Q) at hnrm
  have hqt : trR (Qᴴ*Q) = (q:ℝ) := by
    rw [hQ.eq,hQ2,trR,hQt]
    simp
  rw [hqt] at hnrm
  -- Use the real trace of the projector explicitly.
  have hnrm' : trR (H*H) ≤ (4:ℝ)^n*(q:ℝ) := by
    rw [hH.eq] at hnrm
    exact hnrm
  have ho := invTensor_order_sharp Q (projection_psd Q hQ hQ2)
    (complement_projection_psd Q hQ hQ2)
  have h := sharp_rank_trace V (projectedDilation V) H (q:ℝ) ((4:ℝ)^n)
    (((5:ℝ)^n-1)/2) (by positivity) hV hH htr hzero hnrm' ho
  have hcoef : 4*(4:ℝ)^n+2*(((5:ℝ)^n-1)/2) = errorCoefficient n := by
    unfold errorCoefficient
    rw [pow_succ]
    ring
  rw [hcoef] at h
  have hcast : (q:ℝ) = (3:ℝ)^n*(r:ℝ)-(s:ℝ) := by
    dsimp [q]
    rw [Nat.cast_sub hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [hcast] at h
  exact h


theorem errorCoefficient_nonneg (n : ℕ) : 0 ≤ errorCoefficient n := by
  unfold errorCoefficient
  have h : (1:ℝ) ≤ 5^n := one_le_pow₀ (by norm_num)
  linarith [show 0 ≤ (4:ℝ)^(n+1) by positivity]

/-- The stronger quantitative inequality, for every allowed error. -/
theorem wernerHolevo_sharp_ratio (n r s : ℕ) (hr : 0 < r)
    (V : Dilation n r s) (hV : Vᴴ*V=1) (ε : ℝ) (he : 0 ≤ ε)
    (hdiamond : diamondErrorAtMost (dilationChoi V) (wernerHolevoChoi n) ε) :
    (3:ℝ)^n * (1-errorCoefficient n*ε/2) ≤ (s:ℝ)/(r:ℝ) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hc := errorCoefficient_nonneg n
  apply (le_div_iff₀ hr').2
  by_cases hs : s ≤ 3^n*r
  · have h := sharp_defect_bound V hV hs
    have hd := leakage_bound V hr ε hdiamond
    have hh := mul_le_mul_of_nonneg_left hd hc
    linarith [show (3:ℝ)^n*(1-errorCoefficient n*ε/2)*(r:ℝ) =
      (3:ℝ)^n*(r:ℝ)-errorCoefficient n*((3:ℝ)^n*(r:ℝ)*ε/2) by ring]
  · have h : (3:ℝ)^n*(r:ℝ) ≤ (s:ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hs))
    have hh := mul_nonneg (show 0 ≤ (3:ℝ)^n*(r:ℝ) by positivity) (mul_nonneg hc he)
    nlinarith [h,hh]

theorem wernerHolevo_sharp_window (n r s : ℕ) (hr : 0 < r)
    (V : Dilation n r s) (hV : Vᴴ*V=1) (ε : ℝ) (he : 0 ≤ ε)
    (he' : errorCoefficient n*ε ≤ 1)
    (hdiamond : diamondErrorAtMost (dilationChoi V) (wernerHolevoChoi n) ε) :
    (3:ℝ)^n/2 ≤ (s:ℝ)/(r:ℝ) := by
  have h := wernerHolevo_sharp_ratio n r s hr V hV ε he hdiamond
  have hh := mul_le_mul_of_nonneg_left he' (show 0 ≤ (3:ℝ)^n by positivity)
  linarith

/-- A stronger explicit witness c=1 for the registered statement. -/
theorem wernerHolevo_registered_one (n r s : ℕ) (hn : 0 < n) (hr : 0 < r)
    (V : Dilation n r s) (hV : Vᴴ*V=1) (ε : ℝ) (he : 0 ≤ ε)
    (he' : ε ≤ 1/((3:ℝ)^n)^4)
    (hdiamond : diamondErrorAtMost (dilationChoi V) (wernerHolevoChoi n) ε) :
    (3:ℝ)^n/2 ≤ (s:ℝ)/(r:ℝ) := by
  apply wernerHolevo_sharp_window n r s hr V hV ε he _ hdiamond
  have h := mul_le_mul_of_nonneg_right (errorCoefficient_le_d4 n hn) he
  have h' := (le_div_iff₀ (show 0 < ((3:ℝ)^n)^4 by positivity)).mp he'
  nlinarith

#print axioms wernerHolevo_registered_one
#print axioms sharp_rank_trace
#print axioms sharp_defect_bound
#print axioms wernerHolevo_sharp_ratio
#print axioms wernerHolevo_sharp_window

end
end PC870Development

open PC000870 in
open scoped Matrix in
theorem wernerHolevo_sharp_work_ratio :
    ∀ (n r s : ℕ), 0 < n → 0 < r → r ≤ s →
      ∀ (V : Matrix (Qutrits n × Fin s) (Qutrits n × Fin r) ℂ),
        Vᴴ * V = 1 →
        ∀ ε : ℝ, 0 ≤ ε →
          diamondErrorAtMost (dilationChoi V) (wernerHolevoChoi n) ε →
            (3 : ℝ)^n * (1-((4:ℝ)^(n+1)+(5:ℝ)^n-1)*ε/2) ≤ (s:ℝ)/(r:ℝ) := by
  intro n r s hn hr hrs V hV ε he hdiamond
  exact PC870Development.wernerHolevo_sharp_ratio n r s hr V hV ε he hdiamond

#print axioms wernerHolevo_sharp_work_ratio

end PC870ModuleSharpFinal
