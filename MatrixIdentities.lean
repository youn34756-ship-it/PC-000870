import Mathlib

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
