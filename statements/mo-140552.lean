import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dependence of the constant in Korn's inequality on the domain

Source: https://mathoverflow.net/questions/140552
Credit: @Jingbei-Bai

The geometric question is made precise here by asking whether the diameter alone
controls a positive constant in the displayed nonhomogeneous Korn inequality.
The theorem gives the negative answer in dimension three on open rectangular
boxes with unit diagonal. These boxes have unit Euclidean diameter and have a
common bound for the slopes of their local boundary graphs. Smooth fields on
the ambient space already witness failure of a uniform constant.
-/

namespace OMA.S_mo_140552

open MeasureTheory Set
open scoped BigOperators ContDiff

abbrev Space := Fin 3 → ℝ

/-- The open rectangular box centered at zero with the specified half lengths. -/
def box (b : Space) : Set Space :=
  univ.pi (fun i => Ioo (-b i) (b i))

noncomputable def entry (v : Space → Space) (x : Space) (i j : Fin 3) : ℝ :=
  (fderiv ℝ v x (Pi.single j 1)) i

def displacement (v : Space → Space) (x : Space) : ℝ :=
  ∑ i, (v x i) ^ 2

noncomputable def gradient (v : Space → Space) (x : Space) : ℝ :=
  ∑ i, ∑ j, (entry v x i j) ^ 2

noncomputable def strain (v : Space → Space) (x : Space) : ℝ :=
  ∑ i, ∑ j, ((entry v x i j + entry v x j i) / 2) ^ 2

theorem main :
    ∀ c : ℝ, 0 < c →
      ∃ b : Space, (∀ i, 0 < b i) ∧ (∑ i, (2 * b i) ^ 2) = 1 ∧
        ∃ v : Space → Space, ContDiff ℝ ∞ v ∧
          (∫ x in box b, strain v x + displacement v x) <
            c * (∫ x in box b, gradient v x + displacement v x) := by
  sorry

end OMA.S_mo_140552
