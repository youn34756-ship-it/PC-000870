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
