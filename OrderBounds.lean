import TensorMaps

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

theorem tensor_signed_cp {n : ℕ} (a b i j : Qutrits n) :
    (∑ z : Labels n, (tensorWeight z:ℂ)*tensorOp z a i*star (tensorOp z b j)) =
      tensorKernel invKernel a b i j := by
  simp only [tensorWeight,tensorOp,tensorKernel,Complex.ofReal_prod,star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum]
  simp_rw [local_signed_cp]

theorem tensor_absolute_cp {n : ℕ} (a b : Qutrits n) :
    (∑ z : Labels n, ∑ i : Qutrits n,
      ((|tensorWeight z|:ℝ):ℂ)*tensorOp z a i*star (tensorOp z b i)) =
      (5:ℂ)^n*(if a=b then 1 else 0) := by
  simp only [tensorWeight,tensorOp,abs_prod,Complex.ofReal_prod,star_prod,
    ← Finset.prod_mul_distrib]
  simp_rw [← Fintype.prod_sum]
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
    (liftedOp z * X * (liftedOp z)ᴴ) (i,u) (j,v) =
      ∑ p : Qutrits n × Qutrits n,
        tensorOp z i p.1 * X (p.1,u) (p.2,v) * star (tensorOp z j p.2) := by
  classical
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,liftedOp,
    apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_mul]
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
      star (tensorOp z j p.2))*X (p.1,u) (p.2,v) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z _
        ring
    _ = _ := by rw [tensor_signed_cp]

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
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : u=w <;> by_cases hv : v=w
    · exact False.elim (h (hw.trans hv.symm))
    all_goals simp [hw,hv,apply_ite star]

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
