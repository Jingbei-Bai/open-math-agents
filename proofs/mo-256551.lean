import OMAStatements.S_mo_256551
import Mathlib.Tactic.Linarith

private lemma integrateByParts (u v : ℝ → ℝ) (R : ℝ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (∫ z in (0 : ℝ)..R, u z * deriv v z) =
      u R * v R - u 0 * v 0 - ∫ z in (0 : ℝ)..R, deriv u z * v z := by
  have hud : Continuous (deriv u) := (hu.deriv' (n := 0)).continuous
  have hvd : Continuous (deriv v) := (hv.deriv' (n := 0)).continuous
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z _ => (hu.differentiable (by decide) z).hasDerivAt)
    (fun z _ => (hv.differentiable (by decide) z).hasDerivAt)
    (hud.intervalIntegrable 0 R) (hvd.intervalIntegrable 0 R)

theorem OMA.solution : type_of% @OMA.S_mo_256551.main := by
  intro a b c φ R hR ha hb hc hφ hφR hφdR eqn
  have ha₁ : ContDiff ℝ 1 a := ha.of_le (by decide)
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by decide)
  have hda : ContDiff ℝ 1 (deriv a) := ha.deriv'
  have hdφ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have ca : Continuous (deriv (deriv a)) := (hda.deriv' (n := 0)).continuous
  have cb : Continuous (deriv b) := (hb.deriv' (n := 0)).continuous
  have cφ : Continuous (deriv φ) := hdφ.continuous
  have cdφ : Continuous (deriv (deriv φ)) := (hdφ.deriv' (n := 0)).continuous
  have iA : IntervalIntegrable (fun z => a z * deriv (deriv φ) z) MeasureTheory.volume 0 R :=
    (ha.continuous.mul cdφ).intervalIntegrable 0 R
  have iB : IntervalIntegrable (fun z => b z * deriv φ z) MeasureTheory.volume 0 R :=
    (hb.continuous.mul cφ).intervalIntegrable 0 R
  have iC : IntervalIntegrable (fun z => c z * φ z) MeasureTheory.volume 0 R :=
    (hc.mul hφ.continuous).intervalIntegrable 0 R
  have jA : IntervalIntegrable (fun z => deriv (deriv a) z * φ z) MeasureTheory.volume 0 R :=
    (ca.mul hφ.continuous).intervalIntegrable 0 R
  have jB : IntervalIntegrable (fun z => deriv b z * φ z) MeasureTheory.volume 0 R :=
    (cb.mul hφ.continuous).intervalIntegrable 0 R
  have hz : (∫ z in (0 : ℝ)..R, (deriv (deriv a) z + deriv b z + c z) * φ z) = 0 := by
    rw [intervalIntegral.integral_of_le hR.le]
    calc
      _ = ∫ _ in Set.Ioc (0 : ℝ) R, (0 : ℝ) := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        change (deriv (deriv a) z + deriv b z + c z) * φ z = 0
        rw [eqn z hz.1, zero_mul]
      _ = 0 := by simp
  rw [intervalIntegral.integral_add (iA.sub iB) iC, intervalIntegral.integral_sub iA iB]
  rw [integrateByParts a (deriv φ) R ha₁ hdφ, integrateByParts (deriv a) φ R hda hφ₁,
    integrateByParts b φ R hb hφ₁, hφR, hφdR]
  simp only [mul_zero, zero_sub]
  simp_rw [add_mul] at hz
  rw [intervalIntegral.integral_add (jA.add jB) iC, intervalIntegral.integral_add jA jB] at hz
  linarith

