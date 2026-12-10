import ChoiLeakage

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
