import OMAStatements.S_mo_140552

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace OMA.S_mo_140552

private def coord (i : Fin 3) : Space →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private def turn : Space →L[ℝ] Space :=
  ContinuousLinearMap.pi ![0, -coord 2, coord 1]

private lemma turn_apply (x : Space) :
    turn x = ![0, -x 2, x 1] := by
  ext i
  fin_cases i <;> rfl

private lemma entry_turn (x : Space) (i j : Fin 3) :
    entry turn x i j = (if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0) := by
  rw [entry, turn.fderiv, turn_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff]

private lemma displacement_turn (x : Space) : displacement turn x = x 2 ^ 2 + x 1 ^ 2 := by
  simp [displacement, Fin.sum_univ_three, turn_apply]

private lemma gradient_turn (x : Space) : gradient turn x = 2 := by
  norm_num [gradient, Fin.sum_univ_three, entry_turn, Fin.ext_iff]

private lemma strain_turn (x : Space) : strain turn x = 0 := by
  norm_num [strain, Fin.sum_univ_three, entry_turn, Fin.ext_iff]

private lemma box_volume (b : Space) (hb : ∀ i, 0 < b i) :
    0 < (volume : Measure Space).real (box b) ∧ volume (box b) < ⊤ := by
  have hopen : IsOpen (box b) := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hmem : (0 : Space) ∈ box b := by
    intro i _
    simpa using And.intro (neg_lt_zero.mpr (hb i)) (hb i)
  have hcomp : IsCompact (univ.pi (fun i => Icc (-b i) (b i))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : box b ⊆ univ.pi (fun i => Icc (-b i) (b i)) :=
    pi_mono (fun _ _ => Ioo_subset_Icc_self)
  have hfinite : volume (box b) < ⊤ := lt_of_le_of_lt (measure_mono hsub) hcomp.measure_lt_top
  exact ⟨ENNReal.toReal_pos (ne_of_gt (hopen.measure_pos volume ⟨0, hmem⟩)) (ne_of_lt hfinite), hfinite⟩

private lemma turn_integrable (b : Space) (d : ℝ) :
    IntegrableOn (fun x => d + displacement turn x) (box b) := by
  have hcont : Continuous (fun x : Space => d + displacement turn x) := by
    simp only [displacement_turn]
    exact continuous_const.add (((continuous_apply 2).pow 2).add ((continuous_apply 1).pow 2))
  have hcomp : IsCompact (univ.pi (fun i => Icc (-b i) (b i))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set (pi_mono (fun _ _ => Ioo_subset_Icc_self))

private lemma small_displacement (h : ℝ) (hpos : 0 < h) (b : Space)
    (h₁ : b 1 = h) (h₂ : b 2 = h) (x : Space) (hx : x ∈ box b) :
    displacement turn x ≤ 2 * h ^ 2 := by
  have hx₁ : x 1 ∈ Ioo (-h) h := by simpa [h₁] using hx 1 (mem_univ 1)
  have hx₂ : x 2 ∈ Ioo (-h) h := by simpa [h₂] using hx 2 (mem_univ 2)
  have sq₁ : (x 1) ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs (x 1), ← sq_abs h, abs_of_pos hpos]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hx₁.1.le, hx₁.2.le⟩) _
  have sq₂ : (x 2) ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs (x 2), ← sq_abs h, abs_of_pos hpos]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hx₂.1.le, hx₂.2.le⟩) _
  rw [displacement_turn]
  linarith

end OMA.S_mo_140552

open OMA.S_mo_140552 in
theorem OMA.solution : type_of% @OMA.S_mo_140552.main := by
  intro c hc
  let h := min (1 / 4 : ℝ) (Real.sqrt c / 2)
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have hquarter : h ≤ 1 / 4 := min_le_left _ _
  have hsqrt : h ≤ Real.sqrt c / 2 := min_le_right _ _
  have hs : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
  have hsmall : h ^ 2 < c := by
    have hb := mul_nonneg (sub_nonneg.mpr hsqrt) (show 0 ≤ Real.sqrt c / 2 + h by positivity)
    nlinarith
  have hl : 0 < 1 - 8 * h ^ 2 := by
    have hb := mul_nonneg (sub_nonneg.mpr hquarter) (show 0 ≤ 1 / 4 + h by positivity)
    nlinarith
  let b : Space := ![Real.sqrt (1 - 8 * h ^ 2) / 2, h, h]
  have hb : ∀ i, 0 < b i := by
    intro i
    fin_cases i
    · change 0 < Real.sqrt (1 - 8 * h ^ 2) / 2
      positivity
    · exact hh
    · exact hh
  have hdiag : (∑ i, (2 * b i) ^ 2) = 1 := by
    simp [Fin.sum_univ_three, b]
    nlinarith [Real.sq_sqrt hl.le]
  refine ⟨b, hb, hdiag, turn, turn.contDiff, ?_⟩
  have hbox : MeasurableSet (box b) :=
    (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).measurableSet
  obtain ⟨hvol, hfinite⟩ := box_volume b hb
  have hU : IntegrableOn (displacement turn) (box b) := by
    simpa using turn_integrable b 0
  have hG : IntegrableOn (fun x => 2 + displacement turn x) (box b) :=
    turn_integrable b 2
  have hA : (∫ x in box b, displacement turn x) ≤
      (2 * h ^ 2) * (volume : Measure Space).real (box b) := by
    rw [mul_comm (2 * h ^ 2), ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hU (integrableOn_const (ne_of_lt hfinite)) hbox
      (small_displacement h hh b rfl rfl)
  have hB : 2 * (volume : Measure Space).real (box b) ≤
      (∫ x in box b, 2 + displacement turn x) := by
    rw [mul_comm (2 : ℝ), ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (ne_of_lt hfinite)) hG hbox
      (fun x _ => by rw [displacement_turn]; exact le_add_of_nonneg_right (by positivity))
  simp only [strain_turn, zero_add, gradient_turn]
  calc
    _ ≤ (2 * h ^ 2) * (volume : Measure Space).real (box b) := hA
    _ < c * (2 * (volume : Measure Space).real (box b)) := by
      rw [mul_comm 2, mul_assoc]
      exact mul_lt_mul_of_pos_right hsmall (mul_pos (by norm_num) hvol)
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hc.le

