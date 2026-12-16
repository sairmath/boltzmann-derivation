module

public import Boltzmann.Molecule.MixedFixedRootCompositionReorderStatement

/-!
# Equation (9.66) on a co-spine: the remaining operator and `B_{N{3}}`

Locked arXiv:2408.07818v3, (9.65)–(9.66) and the explanation after (9.66)
(printed pp. 87–88).

The co-spine integral of Stage A already integrates every selected angle
outermost (`mixedFixedRootComposition`). Here its selected cross sections are
pulled out of the operator: at EVERY angle tuple and for every measurable test,
`coSpineIntegral … θ Q = unweighted … θ (obs ↦ obs.1 * Q obs.2)`
(`coSpineIntegral_eq_unweighted`), where the scalar slot `obs.1` accumulates
`B_{N{3}} = ∏ ((v_{e1(n)} - v_{e2(n)})·ω_n)_-` and `unweighted` is the
remaining operator `I^{¬N{3}}_{M′}`. Together with Stage A this is (9.66) on
every co-spine (`eq966`), for the same original `Q`, every schedule and
presentation family, and the original epsilon normalization.

The operator algebra used downstream is proved here as well: joint
measurability in an external parameter and the angles, monotonicity,
finite constant factors, and Tonelli for an independent s-finite parameter.

Only independent parameters move; no kept kernel is permuted, no anchor is
frozen, and no almost-everywhere statement is transferred to a fixed angle.
Not claimed: any reader identity of the selected parameters (separate
targets in `MixedFixedRootCompositionReorderStatement`) or any estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

private theorem measurable_step_observation_parameter
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (K : Kernel X Y) [IsSFiniteKernel K]
    {H : Theta × (ℝ≥0∞ × Y) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × (ℝ≥0∞ × X) =>
      c * ∫⁻ output, H (input.1, (input.2.1, output)) ∂K input.2.2) := by
  let lifted : Kernel (Theta × (ℝ≥0∞ × X)) Y :=
    K.comap (fun input => input.2.2) measurable_snd.snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (Theta × (ℝ≥0∞ × X)) × Y =>
      H (point.1.1, (point.1.2.1, point.2))) :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  have integral : Measurable (fun input : Theta × (ℝ≥0∞ × X) =>
      ∫⁻ output, H (input.1, (input.2.1, output)) ∂K input.2.2) := by
    simpa only [lifted, Kernel.comap_apply] using
      (hBody.lintegral_kernel_prod_right' (κ := lifted))
  exact measurable_const.mul integral

private theorem measurable_selected_observation_parameter
    {X Y A Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Theta]
    {f : X × A → ℝ≥0∞} {r : X × A → Y}
    (hf : Measurable f) (hr : Measurable r)
    {H : Theta × (ℝ≥0∞ × Y) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun point : (Theta × A) × (ℝ≥0∞ × X) =>
      H (point.1.1, (f (point.2.2, point.1.2) * point.2.1,
          r (point.2.2, point.1.2)))) := by
  have inputMeas : Measurable (fun point : (Theta × A) × (ℝ≥0∞ × X) =>
      (point.2.2, point.1.2)) := measurable_snd.snd.prodMk measurable_fst.snd
  have hFlux := hf.comp inputMeas
  have hRead := hr.comp inputMeas
  exact hH.comp (measurable_fst.fst.prodMk
    ((hFlux.mul measurable_snd.fst).prodMk hRead))

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Joint measurability of the remaining operator in an external parameter
and the selected angles, through the SAME dependent kept kernels. -/
theorem measurable_unweighted_parameter (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices spine)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) →
        ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles spine d =>
        unweighted spine choices full d epsilon input.2 (fun obs => H (input.1, obs))) := by
  induction spine with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      have body : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          H (point.1, (1, point.2))) :=
        hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      exact measurable_const.mul
        ((body.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst)
  | @kept data wf selection step free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices
        (measurable_step_observation_parameter _ (step.kernel full d epsilon) hH)
  | normalSelect deletion shape free next ih =>
      intro full choices Theta _ H hH
      have hBody := measurable_selected_observation_parameter
        (measurable_flux deletion choices.1) (measurable_restore deletion choices.1 epsilon) hH
      have tailMeas := ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  | collisionSelect path site kind shape free next ih =>
      intro full choices Theta _ H hH
      have hBody := measurable_selected_observation_parameter
        (ActualNormalCStepAngular.measurable_flux _ path site full kind shape choices.1)
        (ActualNormalCStepAngular.measurable_restore _ path site full kind shape choices.1 epsilon)
        hH
      have tailMeas := ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- Measurability in the selected angles of a test that may itself depend on
the angles. -/
theorem measurable_unweighted (spine : CoSpine tree) (choices : Choices spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    {H : Angles spine d × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) →
      ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun theta : Angles spine d =>
      unweighted spine choices full d epsilon theta (fun obs => H (theta, obs))) :=
  (measurable_unweighted_parameter spine d epsilon full choices hH).comp
    (measurable_id.prodMk measurable_id)

/-- Monotonicity of the remaining operator in its test. -/
theorem unweighted_mono (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices spine) (theta : Angles spine d)
      (W V : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∀ obs, W obs ≤ V obs) →
      unweighted spine choices full d epsilon theta W ≤
        unweighted spine choices full d epsilon theta V := by
  induction spine with
  | leaf _ _ =>
      intro full choices theta W V hle
      dsimp only [unweighted]
      gcongr with state
      exact hle (1, state)
  | @kept data wf selection step free next ih =>
      intro full choices theta W V hle
      dsimp only [unweighted]
      refine ih (generalCutOutput_free_isFull _ wf selection full) choices theta _ _ fun obs => ?_
      gcongr with output
      exact hle (obs.1, output)
  | normalSelect deletion shape free next ih =>
      intro full choices theta W V hle
      dsimp only [unweighted]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 _ _ fun obs => hle _
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta W V hle
      dsimp only [unweighted]
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2
        theta.2 _ _ fun obs => hle _

/-- A finite constant factor of the test leaves the remaining operator. -/
theorem unweighted_const_mul (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ)
    (c : ℝ≥0∞) (finite : c ≠ ⊤) :
    ∀ (full : data.IsFull) (choices : Choices spine) (theta : Angles spine d)
      (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      unweighted spine choices full d epsilon theta (fun obs => c * W obs) =
        c * unweighted spine choices full d epsilon theta W := by
  induction spine with
  | leaf _ _ =>
      intro full choices theta W
      dsimp only [unweighted]
      rw [lintegral_const_mul' c _ finite, mul_left_comm]
  | @kept data wf selection step free next ih =>
      intro full choices theta W
      dsimp only [unweighted]
      have inside : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, c * W (obs.1, output) ∂step.kernel full d epsilon obs.2) =
          (fun obs => c * (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, W (obs.1, output) ∂step.kernel full d epsilon obs.2)) := by
        funext obs
        rw [lintegral_const_mul' c _ finite, mul_left_comm]
      rw [inside]
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices theta _
  | normalSelect deletion shape free next ih =>
      intro full choices theta W
      dsimp only [unweighted]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 _
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta W
      dsimp only [unweighted]
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2
        theta.2 _

private theorem weighted_step_lintegral
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (K : Kernel X Y) [IsSFiniteKernel K]
    (nu : Measure Theta) [SFinite nu]
    {H : Theta × Y → ℝ≥0∞} (hH : Measurable H) (state : X) :
    c * (∫⁻ output, ∫⁻ theta, H (theta, output) ∂nu ∂K state) =
      ∫⁻ theta, c * ∫⁻ output, H (theta, output) ∂K state ∂nu := by
  rw [lintegral_lintegral_swap (f := fun output theta => H (theta, output))
    (hH.comp measurable_swap).aemeasurable]
  exact (lintegral_const_mul' c _ hc).symm

/-- At every angle tuple, an independent s-finite parameter integral
commutes with the SAME remaining operator. -/
theorem unweighted_lintegral (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices spine) (theta : Angles spine d)
      {Theta : Type*} [MeasurableSpace Theta] (nu : Measure Theta) [SFinite nu]
      {H : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) →
        ℝ≥0∞},
      Measurable H →
      unweighted spine choices full d epsilon theta
          (fun obs => ∫⁻ parameter, H (parameter, obs) ∂nu) =
        ∫⁻ parameter, unweighted spine choices full d epsilon theta
          (fun obs => H (parameter, obs)) ∂nu := by
  induction spine with
  | @leaf data wf =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [unweighted]
      have body : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          H (point.1, (1, point.2))) :=
        hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      rw [lintegral_lintegral_swap (f := fun output parameter => H (parameter, (1, output)))
        (body.comp measurable_swap).aemeasurable]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  | @kept data wf selection step free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [unweighted]
      have swapped :
          (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData data wf selection true).incidence =>
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d
                (generalCutOutputData data wf selection false).incidence epsilon) *
              ∫⁻ output, ∫⁻ parameter, H (parameter, (obs.1, output)) ∂nu
                ∂step.kernel full d epsilon obs.2) =
          (fun obs => ∫⁻ parameter, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
                (generalCutOutputData data wf selection false).incidence epsilon) *
              ∫⁻ output, H (parameter, (obs.1, output)) ∂step.kernel full d epsilon obs.2
            ∂nu) := by
        funext obs
        exact weighted_step_lintegral _ ENNReal.ofReal_ne_top (step.kernel full d epsilon) nu
          (H := fun point => H (point.1, (obs.1, point.2)))
          (hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) obs.2
      rw [swapped]
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices theta nu
        (measurable_step_observation_parameter _ (step.kernel full d epsilon) hH)
  | @normalSelect source target deletion shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [unweighted]
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let body : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) →
          ℝ≥0∞ :=
        fun point => H (point.1, (flux deletion choices.1 point.2.2 theta.1 * point.2.1,
          restore deletion choices.1 epsilon point.2.2 theta.1))
      have inputMeas : Measurable (fun point : Theta ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) =>
          (point.2.2, theta.1)) := measurable_snd.snd.prodMk measurable_const
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun point : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
          A.incidence) => (point.2.2, theta.1)) inputMeas
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun point : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
          A.incidence) => (point.2.2, theta.1)) inputMeas
      have hBody : Measurable body :=
        hH.comp (measurable_fst.prodMk ((hFlux.mul measurable_snd.fst).prodMk hRead))
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 nu (H := body) hBody
  | @collisionSelect source path site kind shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [unweighted]
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let body : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) →
          ℝ≥0∞ :=
        fun point => H (point.1,
          (ActualNormalCStepAngular.flux source path site full kind shape choices.1 point.2.2
              theta.1 * point.2.1,
            ActualNormalCStepAngular.restore source path site full kind shape choices.1 epsilon
              point.2.2 theta.1))
      have inputMeas : Measurable (fun point : Theta ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) =>
          (point.2.2, theta.1)) := measurable_snd.snd.prodMk measurable_const
      have hFlux := (ActualNormalCStepAngular.measurable_flux source path site full kind shape
        choices.1).comp
        (f := fun point : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
          A.incidence) => (point.2.2, theta.1)) inputMeas
      have hRead := (ActualNormalCStepAngular.measurable_restore source path site full kind shape
        choices.1 epsilon).comp
        (f := fun point : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
          A.incidence) => (point.2.2, theta.1)) inputMeas
      have hBody : Measurable body :=
        hH.comp (measurable_fst.prodMk ((hFlux.mul measurable_snd.fst).prodMk hRead))
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2
        theta.2 nu (H := body) hBody

/-! ## `B_{N{3}}` leaves the remaining operator -/

/-- **The cross sections of the selected leaves leave the operator (9.66).**
At EVERY angle tuple, the co-spine integral of a measurable test `Q` is the
remaining operator applied to `B · Q`, where the scalar slot accumulates the
selected cross sections. -/
theorem coSpineIntegral_eq_unweighted (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices spine) (theta : Angles spine d)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable Q →
      coSpineIntegral spine choices full d epsilon theta Q =
        unweighted spine choices full d epsilon theta (fun obs => obs.1 * Q obs.2) := by
  induction spine with
  | leaf _ _ =>
      intro full choices theta Q hQ
      simp only [coSpineIntegral, unweighted, one_mul]
  | @kept data wf selection step free next ih =>
      intro full choices theta Q hQ
      dsimp only [coSpineIntegral, unweighted]
      have hF : Measurable (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, Q output ∂step.kernel full d epsilon state) :=
        measurable_const.mul hQ.lintegral_kernel
      rw [ih (generalCutOutput_free_isFull _ wf selection full) choices theta _ hF]
      congr 1
      funext obs
      rw [lintegral_const_mul obs.1 hQ, mul_left_comm]
  | @normalSelect source target deletion shape free next ih =>
      intro full choices theta Q hQ
      dsimp only [coSpineIntegral, unweighted]
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      have inputMeas : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
          A.incidence => (state, theta.1)) := measurable_id.prodMk measurable_const
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (state, theta.1)) inputMeas
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (state, theta.1)) inputMeas
      have hF : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
          A.incidence => flux deletion choices.1 state theta.1 *
            Q (restore deletion choices.1 epsilon state theta.1)) :=
        hFlux.mul (hQ.comp hRead)
      rw [ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 _ hF]
      congr 1
      funext obs
      rw [mul_comm (flux deletion choices.1 obs.2 theta.1) obs.1, mul_assoc]
  | @collisionSelect source path site kind shape free next ih =>
      intro full choices theta Q hQ
      dsimp only [coSpineIntegral, unweighted]
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      have inputMeas : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
          A.incidence => (state, theta.1)) := measurable_id.prodMk measurable_const
      have hFlux := (ActualNormalCStepAngular.measurable_flux source path site full kind shape
        choices.1).comp
        (f := fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (state, theta.1)) inputMeas
      have hRead := (ActualNormalCStepAngular.measurable_restore source path site full kind
        shape choices.1 epsilon).comp
        (f := fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (state, theta.1)) inputMeas
      have hF : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
          A.incidence => ActualNormalCStepAngular.flux source path site full kind shape
            choices.1 state theta.1 * Q (ActualNormalCStepAngular.restore source path site full
              kind shape choices.1 epsilon state theta.1)) :=
        hFlux.mul (hQ.comp hRead)
      rw [ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2
        theta.2 _ hF]
      congr 1
      funext obs
      rw [mul_comm (ActualNormalCStepAngular.flux source path site full kind shape choices.1
        obs.2 theta.1) obs.1, mul_assoc]

/-- **Equation (9.66) on every co-spine.** The normalized original integral
of every measurable nonnegative `Q` is the integral over the selected angles
`dΩ_{N{3}}` of the remaining operator `I^{¬N{3}}` applied to `B_{N{3}} · Q`;
the geometric choices precede every analytic datum. -/
theorem eq966 : Eq966Statement := by
  intro data wf tree spine full
  obtain ⟨choices, orientations, incoming, law⟩ := mixedFixedRootComposition spine full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he schedule presentations Q hQ
  rw [law d hd epsilon he schedule presentations Q hQ]
  exact lintegral_congr fun theta =>
    coSpineIntegral_eq_unweighted spine d epsilon full choices theta Q hQ

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder
