import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Infinity-norm conditioning of cubic Hermite and cubic B-spline stiffness matrices

Source: https://mathoverflow.net/questions/71813
Credit: @Jingbei-Bai

The interval is uniformly divided into `n` elements. We assemble each
stiffness matrix from its standard polynomial pieces. The Hermite pieces are
normalized by nodal values and physical slopes. In particular, the right-hand
value piece uses the linear factor `h + 2 * (x - t_i)`. This corrects the
sign in the displayed right-hand piece in the question and gives the intended
C¹ basis.

The B-splines use the normalized Cox–de Boor recurrence with fourfold end
knots and double interior knots. We drop the first and last basis functions
for the homogeneous endpoint conditions. The coefficients are integrable,
as required to form the displayed stiffness integrals. The comparison is
stated for invertible matrices so that the inverse in the condition number
is defined.
-/

namespace OMA.S_mo_71813

open MeasureTheory Polynomial Set
open scoped BigOperators Interval Polynomial

abbrev Pieces (n : ℕ) := Fin n → Fin (2 * n) → ℝ[X]

noncomputable def mesh (n i : ℕ) : ℝ := (i : ℝ) / n

noncomputable def hermitePiece (n : ℕ) (e : Fin n) (j : Fin (2 * n)) : ℝ[X] :=
  let h : ℝ := 1 / (n : ℝ)
  let t := C (h⁻¹) * (X - C (mesh n e.val))
  if j.val < n - 1 then
    let i := j.val + 1
    if e.val = i then 1 - 3 * t ^ 2 + 2 * t ^ 3
    else if e.val + 1 = i then 3 * t ^ 2 - 2 * t ^ 3
    else 0
  else
    let i := j.val - (n - 1)
    if e.val = i then C h * (t - 2 * t ^ 2 + t ^ 3)
    else if e.val + 1 = i then C h * (-t ^ 2 + t ^ 3)
    else 0

noncomputable def doubleKnot (n i : ℕ) : ℝ :=
  if i < 4 then 0
  else if i < 2 * n + 2 then mesh n ((i - 4) / 2 + 1)
  else 1

/-- Cox–de Boor polynomial on a knot span, selected by an interior sample
point. Inverse zero implements omission of a zero-denominator term. -/
noncomputable def coxPiece (knot : ℕ → ℝ) (sample : ℝ) : ℕ → ℕ → ℝ[X]
  | 0, i => if knot i ≤ sample ∧ sample < knot (i + 1) then 1 else 0
  | p + 1, i =>
    C ((knot (i + p + 1) - knot i)⁻¹) * (X - C (knot i)) * coxPiece knot sample p i +
    C ((knot (i + p + 2) - knot (i + 1))⁻¹) * (C (knot (i + p + 2)) - X) *
      coxPiece knot sample p (i + 1)

noncomputable def bsplinePiece (n : ℕ) (e : Fin n) (j : Fin (2 * n)) : ℝ[X] :=
  coxPiece (doubleKnot n) ((mesh n e.val + mesh n (e.val + 1)) / 2) 3 (j.val + 1)

noncomputable def stiffness {n : ℕ} (basis : Pieces n) (a b : ℝ → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun i j => ∑ e : Fin n, ∫ x in mesh n e.val..mesh n (e.val + 1),
    a x * ((basis e i).derivative.eval x * (basis e j).derivative.eval x) +
    b x * ((basis e i).eval x * (basis e j).eval x)

noncomputable def rowNorm {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin m => ∑ j : Fin m, |K i j|))

noncomputable def conditionInfinity {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  rowNorm K * rowNorm K⁻¹

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (a b : ℝ → ℝ),
      (∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ a x) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ b x) →
      IntervalIntegrable a volume 0 1 → IntervalIntegrable b volume 0 1 →
      IsUnit (stiffness (hermitePiece n) a b) →
      IsUnit (stiffness (bsplinePiece n) a b) →
      conditionInfinity (stiffness (bsplinePiece n) a b) ≤
        conditionInfinity (stiffness (hermitePiece n) a b) := by
  sorry

end OMA.S_mo_71813
