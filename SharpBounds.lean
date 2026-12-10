import FinalProof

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
