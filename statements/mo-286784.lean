import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Is there a weak isometric completion to a W²,² isometric immersion?

Source: https://mathoverflow.net/questions/286784
Credit: @Jingbei-Bai

Sobolev spaces on the closed disk are interpreted on its interior. The
completion is represented by the entire matrix of the orientation-preserving
isometry in the ambient coordinate frame. The unknown normal map is its
restriction to the metric normal bundle. Conversely, the tangential differential
and a normal map give this matrix using the smooth orthogonal projections for
the metric. Thus the normal map has W¹,² regularity exactly when the entries of
the completed matrix do, since the tangential differential already has it.
-/

namespace OMA.S_mo_286784

open MeasureTheory Set
open scoped BigOperators ContDiff

abbrev Coordinates (n : ℕ) := Fin n → ℝ

def disk (n : ℕ) : Set (Coordinates n) :=
  {x | (∑ i, (x i) ^ 2) < 1}

def inclusion {k d : ℕ} (x : Coordinates k) : Coordinates d :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else 0

def WeakPartial {k : ℕ} (u v : Coordinates k → ℝ) (j : Fin k) : Prop :=
  ∀ φ : Coordinates k → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ disk k →
      (∫ x in disk k, u x * fderiv ℝ φ x (Pi.single j 1)) =
        -(∫ x in disk k, v x * φ x)

def W12 {k : ℕ} (u : Coordinates k → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (disk k)) ∧
    ∀ j : Fin k, ∃ v : Coordinates k → ℝ,
      MemLp v 2 (volume.restrict (disk k)) ∧ WeakPartial u v j

def W22Jacobian {k d : ℕ} (F : Coordinates k → Coordinates d)
    (J : Coordinates k → Matrix (Fin d) (Fin k) ℝ) : Prop :=
  (∀ a, MemLp (fun x => F x a) 2 (volume.restrict (disk k))) ∧
    ∀ (a : Fin d) (j : Fin k),
      W12 (fun x => J x a j) ∧ WeakPartial (fun x => F x a) (fun x => J x a j) j

def SmoothMetric {d : ℕ} (g : Coordinates d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
    ∀ x, (g x).transpose = g x ∧
      ∀ z : Coordinates d, z ≠ 0 → 0 < ∑ i, ∑ j, z i * g x i j * z j

theorem main :
    ∀ (k d : ℕ) (hkd : k < d) (g : Coordinates d → Matrix (Fin d) (Fin d) ℝ),
      SmoothMetric g →
      ∀ (F : Coordinates k → Coordinates d) (J : Coordinates k → Matrix (Fin d) (Fin k) ℝ),
        W22Jacobian F J →
        (∀ᵐ x ∂(volume.restrict (disk k)), ∀ i j : Fin k,
          ((J x).transpose * J x) i j =
            g (inclusion x) (Fin.castLE hkd.le i) (Fin.castLE hkd.le j)) →
        ∃ Q : Coordinates k → Matrix (Fin d) (Fin d) ℝ,
          (∀ a b, W12 (fun x => Q x a b)) ∧
          (∀ᵐ x ∂(volume.restrict (disk k)),
            (Q x).transpose * Q x = g (inclusion x) ∧ 0 < (Q x).det ∧
              ∀ (a : Fin d) (j : Fin k), Q x a (Fin.castLE hkd.le j) = J x a j) := by
  sorry

end OMA.S_mo_286784
