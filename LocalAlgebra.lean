import MatrixIdentities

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
