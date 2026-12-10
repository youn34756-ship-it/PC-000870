import LocalAlgebra
import Model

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
