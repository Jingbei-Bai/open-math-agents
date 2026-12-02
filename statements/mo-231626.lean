import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Biharmonic equation in a rectangle with some uncommon boundary conditions

Source: https://mathoverflow.net/questions/231626
Credit: @Jingbei-Bai

The equation and conclusion hold in the open rectangle. The edge conditions
hold on the closed sides, including the corners.
-/

namespace OMA.S_mo_231626

open scoped ContDiff

abbrev Plane := ℝ × ℝ

/-- The partial derivative in the first coordinate. -/
noncomputable def partialX (H : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ H z (1, 0)

/-- The partial derivative in the second coordinate. -/
noncomputable def partialY (H : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ H z (0, 1)

/-- The fourth-order operator appearing in the question. -/
noncomputable def biharmonic (H : Plane → ℝ) (z : Plane) : ℝ :=
  partialX (partialX (partialX (partialX H))) z +
    2 * partialX (partialX (partialY (partialY H))) z +
    partialY (partialY (partialY (partialY H))) z

def rectangle (a b : ℝ) : Set Plane :=
  Set.Ioo (-a) a ×ˢ Set.Ioo (-b) b

theorem main :
    ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (H : Plane → ℝ),
      ContDiff ℝ ∞ H →
      (∀ z ∈ rectangle a b, biharmonic H z = 0) →
      (∀ x : ℝ, (x = -a ∨ x = a) → ∀ y ∈ Set.Icc (-b) b,
        partialY (partialY H) (x, y) = 0 ∧ partialX (partialY H) (x, y) = 0) →
      (∀ y : ℝ, (y = -b ∨ y = b) → ∀ x ∈ Set.Icc (-a) a,
        partialX (partialX H) (x, y) = 0 ∧ partialX (partialY H) (x, y) = 0) →
      ∀ z ∈ rectangle a b,
        partialX (partialX H) z = 0 ∧
          partialY (partialY H) z = 0 ∧ partialX (partialY H) z = 0 := by
  sorry

end OMA.S_mo_231626
