import OMAStatements.S_mo_283297
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
Construct the whole-interval linear initial value solutions using Picard–Lindelöf
and a Gronwall bound. Translate between the first-order coordinates and the
actual iterated derivatives, then apply the two-by-two kernel criterion.
-/

open OMA.S_mo_283297
open Set
open scoped ContDiff Matrix NNReal Topology

private abbrev State := Fin 4 → ℝ

/-- Coordinatewise truncation gives a bounded Lipschitz field on the full interval. -/
private def clip (R : ℝ) (y : State) : State := fun i => max (-R) (min R (y i))

private theorem clip_lipschitz (R : ℝ) : LipschitzWith 1 (clip R) := by
  have hc (c : ℝ) : LipschitzWith 1 (fun _ : ℝ => c) :=
    (LipschitzWith.const c).weaken (by simp)
  have hmin : LipschitzWith 1 (fun x : ℝ => min R x) := by
    simpa [Function.comp_def] using lipschitzWith_min.comp ((hc R).prodMk LipschitzWith.id)
  have hmax : LipschitzWith 1 (fun x : ℝ => max (-R) (min R x)) := by
    simpa [Function.comp_def] using lipschitzWith_max.comp ((hc (-R)).prodMk hmin)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff (dist_nonneg : (0 : ℝ) ≤ dist x y)]
  intro i
  exact ((hmax.dist_le_mul (x i) (y i)).trans (by simp [dist_le_pi_dist]))

private theorem clip_norm_le (R : ℝ) (hR : 0 ≤ R) (y : State) : ‖clip R y‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_norm_le_input (R : ℝ) (hR : 0 ≤ R) (y : State) :
    ‖clip R y‖ ≤ ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
  intro i
  have hy := norm_le_pi_norm (f := y) i
  rw [Real.norm_eq_abs, abs_le] at ⊢
  rw [Real.norm_eq_abs, abs_le] at hy
  exact ⟨le_max_of_le_right (le_min (by linarith [norm_nonneg y]) hy.1),
    max_le (by linarith [norm_nonneg y]) ((min_le_right _ _).trans hy.2)⟩

private theorem clip_eq_of_norm_le {R : ℝ} {y : State} (hy : ‖y‖ ≤ R) : clip R y = y := by
  funext i
  have hi := (norm_le_pi_norm (f := y) i).trans hy
  rw [Real.norm_eq_abs, abs_le] at hi
  exact (congrArg (max (-R)) (min_eq_right hi.2)).trans (max_eq_right hi.1)

private theorem state_deriv_right {y y' : ℝ → State}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivWithinAt y (y' t) (Ici t) t := by
  apply (h t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
  exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

private theorem linear_bound {A : ℝ → State →L[ℝ] State} (hA : Continuous A) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ K := by
  obtain ⟨k, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.continuousOn (s := Icc (0 : ℝ) 1))
  exact ⟨‖k‖₊, fun t ht => (hk t ht).trans (le_abs_self k)⟩

private theorem linear_lipschitz {A : ℝ → State →L[ℝ] State} {K : ℝ≥0} {t : ℝ}
    (hk : ‖A t‖ ≤ K) : LipschitzWith K (A t) :=
  (A t).lipschitz.weaken (by exact_mod_cast hk)

/-- Existence on the whole beam interval follows from the bounded truncated
problem and a Gronwall estimate showing that truncation is inactive. -/
private theorem linear_exists {A : ℝ → State →L[ℝ] State} (hA : Continuous A) (y₀ : State) :
    ∃ y : ℝ → State, y 0 = y₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (A t (y t)) (Icc 0 1) t := by
  obtain ⟨K, hk⟩ := linear_bound hA
  let R : ℝ≥0 := (‖y₀‖₊ + 1) * ⟨Real.exp (K : ℝ), (Real.exp_pos _).le⟩
  let F : ℝ → State → State := fun t y => A t (clip (R : ℝ) y)
  let start : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hPicard : IsPicardLindelof F start y₀ (K * R) 0 (K * R) K := by
    constructor
    · intro t ht
      have hF : LipschitzWith K (F t) := by
        simpa [F, Function.comp_def] using (linear_lipschitz (hk t ht)).comp (clip_lipschitz R)
      exact hF.lipschitzOnWith
    · intro y _
      exact (hA.clm_apply continuous_const).continuousOn
    · intro t ht y _
      calc
        ‖F t y‖ ≤ ‖A t‖ * ‖clip (R : ℝ) y‖ := (A t).le_opNorm _
        _ ≤ (K : ℝ) * (R : ℝ) :=
          mul_le_mul (hk t ht) (clip_norm_le R R.2 y) (norm_nonneg _) K.2
        _ = ((K * R : ℝ≥0) : ℝ) := rfl
    · norm_num [start]
  obtain ⟨y, hy₀, hy⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hinit : y 0 = y₀ := hy₀
  have hcont : ContinuousOn y (Icc (0 : ℝ) 1) := fun t ht =>
    (hy t ht).continuousWithinAt
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖y t‖ ≤ ‖y₀‖ * Real.exp ((K : ℝ) * t) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := (K : ℝ)) (ε := 0) hcont (state_deriv_right hy) (by rw [hinit])
      (fun x hx => by
        simp only [add_zero]
        exact ((A x).le_opNorm _).trans
          (mul_le_mul (hk x ⟨hx.1, hx.2.le⟩) (clip_norm_le_input R R.2 (y x))
            (norm_nonneg _) K.2)) t ht
    simpa only [sub_zero, gronwallBound_ε0] using h
  refine ⟨y, hinit, fun t ht => ?_⟩
  have htbound : ‖y t‖ ≤ (R : ℝ) := calc
    _ ≤ ‖y₀‖ * Real.exp ((K : ℝ) * t) := hg t ht
    _ ≤ ‖y₀‖ * Real.exp (K : ℝ) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right K.2 ht.2)) (norm_nonneg _)
    _ ≤ (‖y₀‖ + 1) * Real.exp (K : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = (R : ℝ) := rfl
  simpa only [F, clip_eq_of_norm_le htbound] using hy t ht

private theorem linear_unique {A : ℝ → State →L[ℝ] State} (hA : Continuous A) {y z : ℝ → State}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (A t (y t)) (Icc 0 1) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (A t (z t)) (Icc 0 1) t)
    (h₀ : y 0 = z 0) : EqOn y z (Icc (0 : ℝ) 1) := by
  obtain ⟨K, hk⟩ := linear_bound hA
  apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => (univ : Set State))
    (fun t ht => (linear_lipschitz (hk t ⟨ht.1, ht.2.le⟩)).lipschitzOnWith)
    (fun t ht => (hy t ht).continuousWithinAt) (state_deriv_right hy) (by simp)
    (fun t ht => (hz t ht).continuousWithinAt) (state_deriv_right hz) (by simp) h₀

private theorem beam_uniqueDiff : UniqueDiffOn ℝ beamInterval :=
  uniqueDiffOn_Icc (by norm_num)

private theorem zero_mem_beam : (0 : ℝ) ∈ beamInterval := by norm_num [beamInterval]

private theorem one_mem_beam : (1 : ℝ) ∈ beamInterval := by norm_num [beamInterval]

private theorem interval_inside_beam : Ioo (0 : ℝ) 1 ⊆ beamInterval := Ioo_subset_Icc_self

private theorem beam_derivative_zero (u : ℝ → ℝ) : derivative 0 u = u := by
  funext x
  simp [derivative]

private theorem beam_derivative_succ (n : ℕ) (u : ℝ → ℝ) :
    derivative (n + 1) u = derivWithin (derivative n u) beamInterval :=
  iteratedDerivWithin_succ

private theorem beam_hasDeriv {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u beamInterval)
    {n : ℕ} (hn : n < 4) {t : ℝ} (ht : t ∈ beamInterval) :
    HasDerivWithinAt (derivative n u) (derivative (n + 1) u t) beamInterval t := by
  rw [beam_derivative_succ]
  have hd := hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast hn) beam_uniqueDiff t ht
  exact hd.hasDerivWithinAt

private theorem beam_derivative_continuous {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u beamInterval)
    {n : ℕ} (hn : n ≤ 4) : ContinuousOn (derivative n u) beamInterval :=
  hu.continuousOn_iteratedDerivWithin (by exact_mod_cast hn) beam_uniqueDiff

private theorem axial_hasDeriv (α t : ℝ) :
    HasDerivAt (axialCoefficient α) (-t - α) t := by
  have hf : HasDerivAt (fun x : ℝ => (1 - x ^ 2) / 2) (-(2 * t * 1) / 2) t := by
    simpa [Pi.pow_apply, id] using (((hasDerivAt_id t).pow 2).const_sub 1).div_const 2
  have hg : HasDerivAt (fun x : ℝ => α * (1 - x)) (α * -1) t := by
    simpa [id] using ((hasDerivAt_id t).const_sub 1).const_mul α
  rw [show -t - α = -(2 * t * 1) / 2 + α * -1 from by ring]
  exact hf.add hg

private theorem flux_deriv {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u beamInterval)
    (α : ℝ) {t : ℝ} (ht : t ∈ beamInterval) :
    derivWithin (fun x => axialCoefficient α x * derivative 1 u x) beamInterval t =
      (-t - α) * derivative 1 u t + axialCoefficient α t * derivative 2 u t := by
  have h := (axial_hasDeriv α t).hasDerivWithinAt.mul (beam_hasDeriv hu (n := 1) (by decide) ht)
  change derivWithin (axialCoefficient α * derivative 1 u) beamInterval t = _
  exact h.derivWithin (beam_uniqueDiff t ht)

private theorem beam_equation_closed {η α μ : ℝ} {u : ℝ → ℝ}
    (hu : SolvesBeamODE η α μ u) {t : ℝ} (ht : t ∈ beamInterval) :
    η * derivative 4 u t = μ * u t + (-t - α) * derivative 1 u t +
      axialCoefficient α t * derivative 2 u t := by
  let f : ℝ → ℝ := fun t => η * derivative 4 u t
  let g : ℝ → ℝ := fun t => μ * u t + (-t - α) * derivative 1 u t +
    axialCoefficient α t * derivative 2 u t
  have he : EqOn f g (Ioo (0 : ℝ) 1) := by
    intro t ht
    have h := hu.2 t ht
    rw [flux_deriv hu.1 α (interval_inside_beam ht)] at h
    dsimp [f, g]
    linarith only [h]
  have hf : ContinuousOn f beamInterval :=
    continuousOn_const.mul (beam_derivative_continuous hu.1 (by decide))
  have ha : Continuous (axialCoefficient α) := by unfold axialCoefficient; fun_prop
  have hg : ContinuousOn g beamInterval :=
    ((continuousOn_const.mul hu.1.continuousOn).add
      ((continuous_id.neg.sub continuous_const).continuousOn.mul
        (beam_derivative_continuous hu.1 (by decide)))).add
        (ha.continuousOn.mul (beam_derivative_continuous hu.1 (by decide)))
  have hc : beamInterval ⊆ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact Subset.rfl
  exact he.of_subset_closure hf hg interval_inside_beam hc ht

private def coordinate (i : Fin 4) : State →L[ℝ] ℝ := ContinuousLinearMap.proj i

private noncomputable def place (i : Fin 4) : ℝ →L[ℝ] State :=
  ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.id ℝ ℝ else 0

private noncomputable def entry (i j : Fin 4) : State →L[ℝ] State :=
  (place i).comp (coordinate j)

private noncomputable def system (η α μ t : ℝ) : State →L[ℝ] State :=
  entry 0 1 + entry 1 2 + entry 2 3 + (μ / η) • entry 3 0 +
    ((-t - α) / η) • entry 3 1 + (axialCoefficient α t / η) • entry 3 2

private theorem system_continuous (η α μ : ℝ) : Continuous (system η α μ) := by
  unfold system axialCoefficient
  fun_prop

private theorem entry_apply (i j k : Fin 4) (y : State) :
    entry i j y k = if k = i then y j else 0 := by
  by_cases h : k = i <;> simp [entry, place, coordinate, ContinuousLinearMap.pi_apply, h]

private theorem system_0 (η α μ t : ℝ) (y : State) : system η α μ t y 0 = y 1 := by
  simp [system, entry_apply, show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide]

private theorem system_1 (η α μ t : ℝ) (y : State) : system η α μ t y 1 = y 2 := by
  simp [system, entry_apply, show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide]

private theorem system_2 (η α μ t : ℝ) (y : State) : system η α μ t y 2 = y 3 := by
  simp [system, entry_apply, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 3 by decide]

private theorem system_3 (η α μ t : ℝ) (y : State) :
    system η α μ t y 3 = (μ * y 0 + (-t - α) * y 1 + axialCoefficient α t * y 2) / η := by
  simp [system, entry_apply, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide, smul_eq_mul]
  ring

private noncomputable def scalarState (u : ℝ → ℝ) (t : ℝ) : State :=
  fun i => derivative i.val u t

private theorem scalar_to_state {η α μ : ℝ} {u : ℝ → ℝ} (hη : η ≠ 0)
    (hu : SolvesBeamODE η α μ u) {t : ℝ} (ht : t ∈ beamInterval) :
    HasDerivWithinAt (scalarState u) (system η α μ t (scalarState u t)) beamInterval t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivWithinAt (derivative 0 u) (system η α μ t (scalarState u t) 0) beamInterval t
    rw [system_0]
    exact beam_hasDeriv hu.1 (n := 0) (by decide) ht
  · change HasDerivWithinAt (derivative 1 u) (system η α μ t (scalarState u t) 1) beamInterval t
    rw [system_1]
    exact beam_hasDeriv hu.1 (n := 1) (by decide) ht
  · change HasDerivWithinAt (derivative 2 u) (system η α μ t (scalarState u t) 2) beamInterval t
    rw [system_2]
    exact beam_hasDeriv hu.1 (n := 2) (by decide) ht
  · have he := beam_equation_closed hu ht
    have hd : system η α μ t (scalarState u t) 3 = derivative 4 u t := by
      rw [system_3]
      apply (div_eq_iff hη).2
      simpa [scalarState, beam_derivative_zero, mul_comm, mul_left_comm, mul_assoc] using he.symm
    change HasDerivWithinAt (derivative 3 u) (system η α μ t (scalarState u t) 3) beamInterval t
    rw [hd]
    exact beam_hasDeriv hu.1 (n := 3) (by decide) ht

private theorem derivative_step {u f g : ℝ → ℝ} {n : ℕ}
    (he : EqOn (derivative n u) f beamInterval)
    (h : ∀ t ∈ beamInterval, HasDerivWithinAt f (g t) beamInterval t) :
    EqOn (derivative (n + 1) u) g beamInterval := by
  intro t ht
  rw [beam_derivative_succ, derivWithin_congr he (he ht)]
  exact (h t ht).derivWithin (beam_uniqueDiff t ht)

private theorem state_to_scalar {η α μ : ℝ} (hη : η ≠ 0) {y : ℝ → State}
    (hy : ∀ t ∈ beamInterval, HasDerivWithinAt y (system η α μ t (y t)) beamInterval t) :
    ∃ u : ℝ → ℝ, SolvesBeamODE η α μ u ∧ ∀ t ∈ beamInterval, scalarState u t = y t := by
  let u : ℝ → ℝ := fun t => y t 0
  let g : ℝ → ℝ := fun t => system η α μ t (y t) 3
  have hd (i : Fin 4) (t : ℝ) (ht : t ∈ beamInterval) :
      HasDerivWithinAt (fun x => y x i) (system η α μ t (y t) i) beamInterval t :=
    (hasDerivWithinAt_pi.mp (hy t ht)) i
  have hd₀ (t : ℝ) (ht : t ∈ beamInterval) : HasDerivWithinAt u (y t 1) beamInterval t := by
    simpa only [u, system_0] using hd 0 t ht
  have hd₁ (t : ℝ) (ht : t ∈ beamInterval) :
      HasDerivWithinAt (fun x => y x 1) (y t 2) beamInterval t := by
    simpa only [system_1] using hd 1 t ht
  have hd₂ (t : ℝ) (ht : t ∈ beamInterval) :
      HasDerivWithinAt (fun x => y x 2) (y t 3) beamInterval t := by
    simpa only [system_2] using hd 2 t ht
  have hd₃ (t : ℝ) (ht : t ∈ beamInterval) :
      HasDerivWithinAt (fun x => y x 3) (g t) beamInterval t := hd 3 t ht
  have he₀ : EqOn (derivative 0 u) u beamInterval := by
    rw [beam_derivative_zero]
    exact fun _ _ => rfl
  have he₁ := derivative_step (n := 0) he₀ hd₀
  have he₂ := derivative_step (n := 1) he₁ hd₁
  have he₃ := derivative_step (n := 2) he₂ hd₂
  have he₄ := derivative_step (n := 3) he₃ hd₃
  have hcy : ContinuousOn y beamInterval := fun t ht => (hy t ht).continuousWithinAt
  have hcg : ContinuousOn g beamInterval := by
    exact (coordinate (3 : Fin 4)).continuous.comp_continuousOn
      ((system_continuous η α μ).continuousOn.clm_apply hcy)
  have hu : ContDiffOn ℝ 4 u beamInterval := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 4) beam_uniqueDiff).2
    constructor
    · intro n hn
      interval_cases n
      · exact ContinuousOn.congr (f := u) (fun t ht => (hd₀ t ht).continuousWithinAt) he₀
      · exact ContinuousOn.congr (f := (fun t => y t 1)) (fun t ht => (hd₁ t ht).continuousWithinAt) he₁
      · exact ContinuousOn.congr (f := (fun t => y t 2)) (fun t ht => (hd₂ t ht).continuousWithinAt) he₂
      · exact ContinuousOn.congr (f := (fun t => y t 3)) (fun t ht => (hd₃ t ht).continuousWithinAt) he₃
      · exact hcg.congr he₄
    · intro n hn
      interval_cases n
      · exact DifferentiableOn.congr (f := u) (fun t ht => (hd₀ t ht).differentiableWithinAt) he₀
      · exact DifferentiableOn.congr (f := (fun t => y t 1)) (fun t ht => (hd₁ t ht).differentiableWithinAt) he₁
      · exact DifferentiableOn.congr (f := (fun t => y t 2)) (fun t ht => (hd₂ t ht).differentiableWithinAt) he₂
      · exact DifferentiableOn.congr (f := (fun t => y t 3)) (fun t ht => (hd₃ t ht).differentiableWithinAt) he₃
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · intro t ht
    have htm := interval_inside_beam ht
    have h1 := he₁ htm
    have h2 := he₂ htm
    have h4 := he₄ htm
    rw [flux_deriv hu α htm]
    change derivative 1 u t = y t 1 at h1
    change derivative 2 u t = y t 2 at h2
    change derivative 4 u t = g t at h4
    rw [h4, h1, h2]
    dsimp [g, u]
    rw [system_3, mul_div_cancel₀ _ hη]
    ring
  · intro t ht
    funext i
    fin_cases i
    · exact he₀ ht
    · exact he₁ ht
    · exact he₂ ht
    · exact he₃ ht

private theorem solve_initial {η α μ : ℝ} (hη : η ≠ 0) (c₀ c₁ c₂ c₃ : ℝ) :
    ∃ u : ℝ → ℝ, SolvesBeamODE η α μ u ∧ u 0 = c₀ ∧ derivative 1 u 0 = c₁ ∧
      derivative 2 u 0 = c₂ ∧ derivative 3 u 0 = c₃ := by
  let init : State := ![c₀, c₁, c₂, c₃]
  obtain ⟨y, hy₀, hy⟩ := linear_exists (system_continuous η α μ) init
  obtain ⟨u, hu, hstate⟩ := state_to_scalar hη hy
  have h : scalarState u 0 = init := (hstate 0 zero_mem_beam).trans hy₀
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · simpa [scalarState, init, beam_derivative_zero] using congrFun h (0 : Fin 4)
  · simpa [scalarState, init] using congrFun h (1 : Fin 4)
  · simpa [scalarState, init] using congrFun h (2 : Fin 4)
  · simpa [scalarState, init] using congrFun h (3 : Fin 4)

private theorem solve_unique {η α μ : ℝ} (hη : η ≠ 0) {u v : ℝ → ℝ}
    (hu : SolvesBeamODE η α μ u) (hv : SolvesBeamODE η α μ v)
    (h₀ : u 0 = v 0) (h₁ : derivative 1 u 0 = derivative 1 v 0)
    (h₂ : derivative 2 u 0 = derivative 2 v 0) (h₃ : derivative 3 u 0 = derivative 3 v 0) :
    EqOn u v beamInterval := by
  have hinit : scalarState u 0 = scalarState v 0 := by
    funext i
    fin_cases i
    · simpa [scalarState, beam_derivative_zero] using h₀
    · exact h₁
    · exact h₂
    · exact h₃
  have h := linear_unique (system_continuous η α μ)
    (fun _ ht => scalar_to_state hη hu ht) (fun _ ht => scalar_to_state hη hv ht) hinit
  intro t ht
  simpa [scalarState, beam_derivative_zero] using congrFun (h ht) (0 : Fin 4)

private def combination (c d : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ := c * u t + d * v t

private theorem combination_derivative {u v : ℝ → ℝ} {n : ℕ} (hn : n ≤ 4)
    (hu : ContDiffOn ℝ 4 u beamInterval) (hv : ContDiffOn ℝ 4 v beamInterval)
    (c d : ℝ) {t : ℝ} (ht : t ∈ beamInterval) :
    derivative n (combination c d u v) t = c * derivative n u t + d * derivative n v t := by
  have hc : ContDiffWithinAt ℝ n (fun t => c * u t) beamInterval t :=
    (contDiffOn_const.mul (hu.of_le (by exact_mod_cast hn))) t ht
  have hd : ContDiffWithinAt ℝ n (fun t => d * v t) beamInterval t :=
    (contDiffOn_const.mul (hv.of_le (by exact_mod_cast hn))) t ht
  change iteratedDerivWithin n (fun t => c * u t + d * v t) beamInterval t = _
  simpa only [derivative, iteratedDerivWithin_const_mul_field] using
    iteratedDerivWithin_fun_add ht beam_uniqueDiff hc hd

private theorem combination_solves {η α μ : ℝ} {u v : ℝ → ℝ}
    (hu : SolvesBeamODE η α μ u) (hv : SolvesBeamODE η α μ v) (c d : ℝ) :
    SolvesBeamODE η α μ (combination c d u v) := by
  have hcont : ContDiffOn ℝ 4 (combination c d u v) beamInterval :=
    (contDiffOn_const.mul hu.1).add (contDiffOn_const.mul hv.1)
  refine ⟨hcont, ?_⟩
  intro t ht
  have htm := interval_inside_beam ht
  rw [flux_deriv hcont α htm, combination_derivative (n := 4) (by decide) hu.1 hv.1 c d htm,
    combination_derivative (n := 1) (by decide) hu.1 hv.1 c d htm,
    combination_derivative (n := 2) (by decide) hu.1 hv.1 c d htm]
  unfold combination
  linear_combination c * beam_equation_closed hu htm + d * beam_equation_closed hv htm

private theorem derivatives_congr {n : ℕ} {u v : ℝ → ℝ} (h : EqOn u v beamInterval) :
    EqOn (derivative n u) (derivative n v) beamInterval :=
  iteratedDerivWithin_congr h

private theorem two_by_two_kernel (a b c d : ℝ) :
    a * d - b * c = 0 ↔ ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      a * x + b * y = 0 ∧ c * x + d * y = 0 := by
  constructor
  · intro h
    by_cases hrow : a ≠ 0 ∨ b ≠ 0
    · refine ⟨-b, a, ?_, by ring, by linarith only [h]⟩
      rcases hrow with ha | hb
      · exact Or.inr ha
      · exact Or.inl (neg_ne_zero.mpr hb)
    · simp only [not_or, not_not] at hrow
      rw [hrow.1, hrow.2]
      by_cases hrow2 : c ≠ 0 ∨ d ≠ 0
      · refine ⟨-d, c, ?_, by ring, by ring⟩
        rcases hrow2 with hc | hd
        · exact Or.inr hc
        · exact Or.inl (neg_ne_zero.mpr hd)
      · simp only [not_or, not_not] at hrow2
        exact ⟨1, 0, Or.inl one_ne_zero, by ring, by simp [hrow2.1, hrow2.2]⟩
  · rintro ⟨x, y, hxy, h₁, h₂⟩
    rcases hxy with hx | hy
    · have h : (a * d - b * c) * x = 0 := calc
        _ = d * (a * x + b * y) - b * (c * x + d * y) := by ring
        _ = 0 := by simp [h₁, h₂]
      exact (mul_eq_zero.mp h).resolve_right hx
    · have h : (a * d - b * c) * y = 0 := calc
        _ = a * (c * x + d * y) - c * (a * x + b * y) := by ring
        _ = 0 := by simp [h₁, h₂]
      exact (mul_eq_zero.mp h).resolve_right hy

theorem OMA.solution : type_of% @OMA.S_mo_283297.main := by
  intro η α μ hη
  obtain ⟨v₁, hv₁, hv₁₀, hv₁₁, hv₁₂, hv₁₃⟩ := solve_initial (α := α) (μ := μ) hη 0 0 1 0
  obtain ⟨v₂, hv₂, hv₂₀, hv₂₁, hv₂₂, hv₂₃⟩ := solve_initial (α := α) (μ := μ) hη 0 0 0 1
  refine ⟨v₁, v₂, ⟨hv₁, ⟨hv₁₀, hv₁₁⟩, hv₁₂, hv₁₃⟩, ⟨hv₂, ⟨hv₂₀, hv₂₁⟩, hv₂₂, hv₂₃⟩,
    ?_, ?_, ?_⟩
  · rintro v ⟨hv, ⟨h₀, h₁⟩, h₂, h₃⟩
    exact solve_unique hη hv hv₁ (h₀.trans hv₁₀.symm) (h₁.trans hv₁₁.symm)
      (h₂.trans hv₁₂.symm) (h₃.trans hv₁₃.symm)
  · rintro v ⟨hv, ⟨h₀, h₁⟩, h₂, h₃⟩
    exact solve_unique hη hv hv₂ (h₀.trans hv₂₀.symm) (h₁.trans hv₂₁.symm)
      (h₂.trans hv₂₂.symm) (h₃.trans hv₂₃.symm)
  have hkernel : (endpointMatrix v₁ v₂).det = 0 ↔ ∃ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) ∧
      derivative 2 v₁ 1 * c + derivative 2 v₂ 1 * d = 0 ∧
      derivative 3 v₁ 1 * c + derivative 3 v₂ 1 * d = 0 := by
    simpa [endpointMatrix, Matrix.det_fin_two] using
      two_by_two_kernel (derivative 2 v₁ 1) (derivative 2 v₂ 1) (derivative 3 v₁ 1) (derivative 3 v₂ 1)
  constructor
  · rintro ⟨u, hu, ⟨hu₀, hu₁⟩, hu₂r, hu₃r, hnonzero⟩
    let c := derivative 2 u 0
    let d := derivative 3 u 0
    let w := combination c d v₁ v₂
    have hw : SolvesBeamODE η α μ w := combination_solves hv₁ hv₂ c d
    have hd (n : ℕ) (hn : n ≤ 4) {t : ℝ} (ht : t ∈ beamInterval) :
        derivative n w t = c * derivative n v₁ t + d * derivative n v₂ t :=
      combination_derivative hn hv₁.1 hv₂.1 c d ht
    have h₀ : u 0 = w 0 := by simp [hu₀, w, combination, hv₁₀, hv₂₀]
    have h₁ : derivative 1 u 0 = derivative 1 w 0 := by
      simp [hd 1 (by decide) zero_mem_beam, hu₁, hv₁₁, hv₂₁]
    have h₂ : derivative 2 u 0 = derivative 2 w 0 := by
      simp [hd 2 (by decide) zero_mem_beam, c, hv₁₂, hv₂₂]
    have h₃ : derivative 3 u 0 = derivative 3 w 0 := by
      simp [hd 3 (by decide) zero_mem_beam, d, hv₁₃, hv₂₃]
    have he := solve_unique hη hu hw h₀ h₁ h₂ h₃
    have hcd : c ≠ 0 ∨ d ≠ 0 := by
      by_contra! hzero
      obtain ⟨t, ht, hne⟩ := hnonzero
      apply hne
      rw [he ht]
      simp [w, combination, hzero.1, hzero.2]
    refine hkernel.mpr ⟨c, d, hcd, ?_, ?_⟩
    · have h := (derivatives_congr (n := 2) he one_mem_beam).symm.trans hu₂r
      rw [hd 2 (by decide) one_mem_beam] at h
      simpa only [mul_comm] using h
    · have h := (derivatives_congr (n := 3) he one_mem_beam).symm.trans hu₃r
      rw [hd 3 (by decide) one_mem_beam] at h
      simpa only [mul_comm] using h
  · intro h
    obtain ⟨c, d, hcd, h₂r, h₃r⟩ := hkernel.mp h
    let w := combination c d v₁ v₂
    have hw : SolvesBeamODE η α μ w := combination_solves hv₁ hv₂ c d
    have hd (n : ℕ) (hn : n ≤ 4) {t : ℝ} (ht : t ∈ beamInterval) :
        derivative n w t = c * derivative n v₁ t + d * derivative n v₂ t :=
      combination_derivative hn hv₁.1 hv₂.1 c d ht
    have h₂₀ : derivative 2 w 0 = c := by
      simp [hd 2 (by decide) zero_mem_beam, hv₁₂, hv₂₂]
    have h₃₀ : derivative 3 w 0 = d := by
      simp [hd 3 (by decide) zero_mem_beam, hv₁₃, hv₂₃]
    refine ⟨w, hw, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [w, combination, hv₁₀, hv₂₀]
    · simp [hd 1 (by decide) zero_mem_beam, hv₁₁, hv₂₁]
    · rw [hd 2 (by decide) one_mem_beam]
      simpa only [mul_comm] using h₂r
    · rw [hd 3 (by decide) one_mem_beam]
      simpa only [mul_comm] using h₃r
    · by_contra! hz
      have he : EqOn w (fun _ => (0 : ℝ)) beamInterval := hz
      have hc := derivatives_congr (n := 2) he zero_mem_beam
      have hd' := derivatives_congr (n := 3) he zero_mem_beam
      rw [h₂₀] at hc
      rw [h₃₀] at hd'
      have hc₀ : c = 0 := by simpa [derivative, iteratedDerivWithin_succ] using hc
      have hd₀ : d = 0 := by simpa [derivative, iteratedDerivWithin_succ] using hd'
      exact hcd.elim (fun hn => hn hc₀) (fun hn => hn hd₀)

