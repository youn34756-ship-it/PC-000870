import TensorAlgebra
import TraceEstimate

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
