import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# From boundary data to a whole-space source

Source: https://mathoverflow.net/questions/256551
Credit: @Jingbei-Bai

This is the zero-extension identity applied to each row of the stress
equation, with the other coordinates fixed. Write
`L = ∂ₜ² - A(D)`, with `D_z = i ∂_z`. In a fixed row let `a`, `b` and `c`
be the normal profiles of `A₀σ`, `-i A₁(D')σ` and `(∂ₜ² - A₂(D'))σ`,
respectively. Real and imaginary components satisfy the same identity.
The equation on the positive half-line is `a'' + b' + c = 0`.

Testing the whole-space residual of the zero extensions gives the left side
below. The right side is the action of `a(0) δ₀' + (a'(0) + b(0)) δ₀`.
The upper endpoint may be taken beyond the support of every test function.
The assumptions only concern profiles of an existing half-space solution.
-/

namespace OMA.S_mo_256551

theorem main :
    ∀ (a b c φ : ℝ → ℝ) (R : ℝ), 0 < R →
      ContDiff ℝ 2 a → ContDiff ℝ 1 b → Continuous c → ContDiff ℝ 2 φ →
      φ R = 0 → deriv φ R = 0 →
      (∀ z > 0, deriv (deriv a) z + deriv b z + c z = 0) →
      (∫ z in (0 : ℝ)..R, a z * deriv (deriv φ) z - b z * deriv φ z + c z * φ z) =
        -a 0 * deriv φ 0 + (deriv a 0 + b 0) * φ 0 := by
  sorry

end OMA.S_mo_256551
