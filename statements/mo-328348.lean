import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Is polar decomposition of a smooth map Sobolev?

Source: https://mathoverflow.net/questions/328348
Credit: @Jingbei-Bai

This states the main question about weak first derivatives. A polar factor is
specified by its orthogonal factor and a positive definite stretch, almost
everywhere on the disk.
-/

namespace OMA.S_mo_328348

open MeasureTheory Set
open scoped ContDiff ENNReal Matrix

abbrev Plane := ℝ × ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def disk : Set Plane := {z | z.1 ^ 2 + z.2 ^ 2 < 1}

def closedDisk : Set Plane := {z | z.1 ^ 2 + z.2 ^ 2 ≤ 1}

noncomputable def partialX (u : Plane → ℝ) (z : Plane) : ℝ :=
  deriv (fun x => u (x, z.2)) z.1

noncomputable def partialY (u : Plane → ℝ) (z : Plane) : ℝ :=
  deriv (fun y => u (z.1, y)) z.2

noncomputable def jacobian (f : Plane → Plane) (z : Plane) : Mat :=
  !![partialX (fun v => (f v).1) z, partialY (fun v => (f v).1) z;
     partialX (fun v => (f v).2) z, partialY (fun v => (f v).2) z]

def IsPolarFactor (A Q : Mat) : Prop :=
  Qᵀ * Q = 1 ∧ ∃ U : Mat, U.PosDef ∧ A = Q * U

def closedRectangle (a b : Plane) : Set Plane :=
  Set.Icc a.1 b.1 ×ˢ Set.Icc a.2 b.2

def openRectangle (a b : Plane) : Set Plane :=
  Set.Ioo a.1 b.1 ×ˢ Set.Ioo a.2 b.2

/-- Lebesgue measure on the rectangle, with a half-open convention on the
null boundary. -/
noncomputable def rectangleMeasure (a b : Plane) : Measure Plane :=
  (volume.restrict (Set.Ioc a.1 b.1)).prod (volume.restrict (Set.Ioc a.2 b.2))

def HasWeakGradient (u gx gy : Plane → ℝ) (a b : Plane) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ openRectangle a b →
    (∫ z, u z * partialX φ z ∂rectangleMeasure a b) =
      -(∫ z, gx z * φ z ∂rectangleMeasure a b) ∧
    (∫ z, u z * partialY φ z ∂rectangleMeasure a b) =
      -(∫ z, gy z * φ z ∂rectangleMeasure a b)

/-- Testing on all rectangles with closure in the disk defines the local
Sobolev condition. The support inclusion here entails compact support. -/
def LocalSobolev (p : ℝ) (Q : Plane → Mat) : Prop :=
  ∀ (a b : Plane), a.1 < b.1 → a.2 < b.2 → closedRectangle a b ⊆ disk →
    ∀ i j : Fin 2,
      let u := fun z => Q z i j
      let μ := rectangleMeasure a b
      let exponent := ENNReal.ofReal p
      MemLp u exponent μ ∧ ∃ gx gy : Plane → ℝ,
        MemLp gx exponent μ ∧ MemLp gy exponent μ ∧ HasWeakGradient u gx gy a b

theorem main :
    ∀ (f : Plane → Plane) (Q : Plane → Mat),
      AnalyticOnNhd ℝ f disk → ContDiffOn ℝ ∞ f closedDisk →
      (∀ᵐ z ∂volume.restrict disk, 0 < (jacobian f z).det) →
      (∀ᵐ z ∂volume.restrict disk, IsPolarFactor (jacobian f z) (Q z)) →
      ∃ p : ℝ, 1 ≤ p ∧ LocalSobolev p Q := by
  sorry

end OMA.S_mo_328348
