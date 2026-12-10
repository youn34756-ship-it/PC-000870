import SharpBounds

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
