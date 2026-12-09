import OrderBounds
import KernelProjection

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
