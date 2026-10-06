module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSpine
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSelectedReadback

/-!
# Co-spine composition with `{33B}` leaves

Locked arXiv:2408.07818v3, the induction in the proof of Proposition 8.18
(printed p. 74) on a co-spine: each cut is Proposition 8.14 for the full
current source, with the fixed leaf integrated innermost at the copied
boundary of the SAME free state; a `{33B}` leaf (Proposition 9.3(2),
pp. 78–82) is integrated by its step kernel exactly as a kept leaf.

`exists_compositionB_of_lawful` proves the extended co-spine identity for
every co-spine whose kept leaves satisfy `KeptStepLaw` and whose `{33B}`
leaves satisfy `ThirtyThreeBStepLaw` (the one-step law of a `{33B}` cut; in
Case 3 with the (9.23) indicator of the leaf read on the parent). These are
per-leaf producer obligations, never the whole identity. The identity holds
for EVERY measurable nonnegative `Q`, in every dimension at least two and
for every positive epsilon below the Case 3 thresholds (`SmallB`, no
condition without Case 3 leaves); its left side carries the (9.23)
restriction factor `restrictionB` (identically one without Case 3 leaves).
The factor is moved through every outer node by the free-output readbacks:
`keptStep_lintegral_mul_freeReader`, `twoSidedStepKernel_lintegral_mul_freeReader`
and the selected-node readbacks.

`compositionB_of_lawful` gives the same identity for every schedule and
presentation family of the original full source. The kept leaves satisfy
their laws for every kind (`keptStepLaw_all`, Stage A); `lawfulB_of_laws`
reduces `LawfulB` to the `{33B}` step laws.

## Nonclaims

The `{33B}` step laws are produced in separate files; nothing here assumes
them except as the named per-leaf obligation `LawfulB`. No estimate and no
signed statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

private instance sFinite_actualSourceB (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

/-! ## The per-leaf obligations -/

/-- **The one-step law of a `{33B}` cut**: for every test, the parent's
normalized source of the test times the leaf's (9.23) restriction read on the
parent's fixed output (one for a serial leaf) equals the free output's
normalized source of the leaf's normalized step kernel, below the leaf's
epsilon threshold (none for a serial leaf). This is the proposition to be
proved by the leaf producers; it is not assumed anywhere else. -/
def ThirtyThreeBStepLaw {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    (leaf : TwoSidedLeaf (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)) : Prop :=
  ∀ (full : data.IsFull) (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
    leaf.Small d epsilon →
    ∀ (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞), Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ state, Q state *
              leaf.separationFactor d epsilon (leafReader data wf selection d state)
            ∂actualSource data wf d epsilon) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection true).incidence epsilon) *
          ∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (Out data wf selection false).incidence epsilon) *
            ∫⁻ output, Q output ∂leaf.stepKernel full d epsilon state
            ∂actualSource (Out data wf selection true)
              (generalCutOutputData_wellFormed data wf selection true) d epsilon

/-- Every kept leaf and every `{33B}` leaf of the co-spine satisfies its
one-step law. A conjunction of per-leaf producer obligations only. -/
def LawfulB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : Prop :=
  match spine with
  | .leaf _ _ => True
  | .kept _ step _ next => KeptStepLaw step ∧ LawfulB next
  | .thirtyThreeB _ leaf _ next => ThirtyThreeBStepLaw leaf ∧ LawfulB next
  | .normalSelect _ _ _ next => LawfulB next
  | .collisionSelect _ _ _ _ _ next => LawfulB next

/-- With the `{33B}` step laws of all leaves, every co-spine is lawful (the
kept laws are Stage A's `keptStepLaw_all`). -/
theorem lawfulB_of_laws
    (laws : ∀ {data : MoleculeData} {wf : data.WellFormed}
      {selection : Finset data.incidence.Atom}
      (leaf : TwoSidedLeaf (Out data wf selection false)
        (generalCutOutputData_wellFormed data wf selection false)),
      ThirtyThreeBStepLaw leaf)
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : LawfulB spine := by
  induction spine with
  | leaf _ _ => trivial
  | kept selection step free next ih => exact ⟨keptStepLaw_all step, ih⟩
  | thirtyThreeB selection leaf free next ih => exact ⟨laws leaf, ih⟩
  | normalSelect deletion shape free next ih => exact ih
  | collisionSelect path site kind shape free next ih => exact ih

/-! ## Measurability and parameter integrals -/

private theorem measurable_weighted_step_parameterB
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (K : Kernel X Y) [IsSFiniteKernel K]
    {H : Theta × Y → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × X =>
      c * ∫⁻ output, H (input.1, output) ∂K input.2) := by
  let lifted : Kernel (Theta × X) Y := K.comap Prod.snd measurable_snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (Theta × X) × Y => H (point.1.1, point.2)) :=
    hH.comp (measurable_fst.fst.prodMk measurable_snd)
  have hIntegral : Measurable (fun input : Theta × X =>
      ∫⁻ output, H (input.1, output) ∂K input.2) := by
    simpa only [lifted, Kernel.comap_apply] using
      (hBody.lintegral_kernel_prod_right' (κ := lifted))
  exact measurable_const.mul hIntegral

private theorem weighted_step_lintegralB
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (K : Kernel X Y) [IsSFiniteKernel K]
    (nu : Measure Theta) [SFinite nu]
    {H : Theta × Y → ℝ≥0∞} (hH : Measurable H) (state : X) :
    c * (∫⁻ output, ∫⁻ theta, H (theta, output) ∂nu ∂K state) =
      ∫⁻ theta, c * ∫⁻ output, H (theta, output) ∂K state ∂nu := by
  rw [lintegral_lintegral_swap (f := fun output theta => H (theta, output))
    (hH.comp measurable_swap).aemeasurable]
  exact (lintegral_const_mul' c _ hc).symm

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Joint external-parameter and angle measurability of the extended
co-spine integral. -/
theorem measurable_coSpineIntegralB_parameter
    (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : ChoicesB spine)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × AnglesB spine d =>
        coSpineIntegralB spine choices full d epsilon input.2
          (fun state => H (input.1, state))) := by
  induction spine with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      exact measurable_const.mul
        ((hH.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst)
  | @kept data wf selection step free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices
        (measurable_weighted_step_parameterB _ (step.kernel full d epsilon) hH)
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices
        (measurable_weighted_step_parameterB _ (leaf.stepKernel full d epsilon) hH)
  | @normalSelect source target deletion shape free next ih =>
      intro full choices Theta _ H hH
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      let body : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => flux deletion choices.1 point.2 point.1.2 *
          H (point.1.1, restore deletion choices.1 epsilon point.2 point.1.2)
      have inputMeas : Measurable (fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) := measurable_snd.prodMk measurable_fst.snd
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) inputMeas
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.fst.prodMk hRead))
      have tailMeas := ih freeFull choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × AnglesB next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  | @collisionSelect source path site kind shape free next ih =>
      intro full choices Theta _ H hH
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      let body : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => ActualNormalCStepAngular.flux source path site full kind shape choices.1
            point.2 point.1.2 *
          H (point.1.1, ActualNormalCStepAngular.restore source path site full kind shape choices.1
            epsilon point.2 point.1.2)
      have inputMeas : Measurable (fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) := measurable_snd.prodMk measurable_fst.snd
      have hRead :=
        (ActualNormalCStepAngular.measurable_restore source path site full kind shape choices.1
          epsilon).comp
          (f := fun point : (Theta × AngularVariables d) ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (point.2, point.1.2)) inputMeas
      have hFlux :=
        (ActualNormalCStepAngular.measurable_flux source path site full kind shape choices.1).comp
          (f := fun point : (Theta × AngularVariables d) ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (point.2, point.1.2)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.fst.prodMk hRead))
      have tailMeas := ih freeFull choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × AnglesB next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- At every angle tuple, an independent s-finite parameter integral
commutes with the SAME dependent extended co-spine integral. -/
theorem coSpineIntegralB_lintegral
    (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : ChoicesB spine) (theta : AnglesB spine d)
      {Theta : Type*} [MeasurableSpace Theta] (nu : Measure Theta) [SFinite nu]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      coSpineIntegralB spine choices full d epsilon theta
          (fun state => ∫⁻ parameter, H (parameter, state) ∂nu) =
        ∫⁻ parameter, coSpineIntegralB spine choices full d epsilon theta
          (fun state => H (parameter, state)) ∂nu := by
  induction spine with
  | @leaf data wf =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [coSpineIntegralB]
      rw [lintegral_lintegral_swap (f := fun output parameter => H (parameter, output))
        (hH.comp measurable_swap).aemeasurable]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  | @kept data wf selection step free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [coSpineIntegralB]
      simp_rw [weighted_step_lintegralB _ ENNReal.ofReal_ne_top (step.kernel full d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices theta nu
        (measurable_weighted_step_parameterB _ (step.kernel full d epsilon) hH)
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [coSpineIntegralB]
      simp_rw [weighted_step_lintegralB _ ENNReal.ofReal_ne_top (leaf.stepKernel full d epsilon)
        nu hH]
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices theta nu
        (measurable_weighted_step_parameterB _ (leaf.stepKernel full d epsilon) hH)
  | @normalSelect source target deletion shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [coSpineIntegralB]
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let body : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => flux deletion choices.1 point.2 theta.1 *
          H (point.1, restore deletion choices.1 epsilon point.2 theta.1)
      have inputMeas : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, theta.1)) := measurable_snd.prodMk measurable_const
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, theta.1)) inputMeas
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, theta.1)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.prodMk hRead))
      have same :
          (fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            flux deletion choices.1 state theta.1 *
              ∫⁻ parameter, H (parameter, restore deletion choices.1 epsilon state theta.1) ∂nu) =
          (fun state => ∫⁻ parameter, body (parameter, state) ∂nu) := by
        funext state
        exact (lintegral_const_mul' (flux deletion choices.1 state theta.1) _
          (by exact ENNReal.ofReal_ne_top)).symm
      rw [same]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 nu hBody
  | @collisionSelect source path site kind shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [coSpineIntegralB]
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let body : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => ActualNormalCStepAngular.flux source path site full kind shape choices.1
            point.2 theta.1 *
          H (point.1, ActualNormalCStepAngular.restore source path site full kind shape choices.1
            epsilon point.2 theta.1)
      have inputMeas : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, theta.1)) := measurable_snd.prodMk measurable_const
      have hRead :=
        (ActualNormalCStepAngular.measurable_restore source path site full kind shape choices.1
          epsilon).comp
          (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (point.2, theta.1)) inputMeas
      have hFlux :=
        (ActualNormalCStepAngular.measurable_flux source path site full kind shape choices.1).comp
          (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (point.2, theta.1)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.prodMk hRead))
      have same :
          (fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            ActualNormalCStepAngular.flux source path site full kind shape choices.1 state theta.1 *
              ∫⁻ parameter, H (parameter,
                ActualNormalCStepAngular.restore source path site full kind shape choices.1
                  epsilon state theta.1) ∂nu) =
          (fun state => ∫⁻ parameter, body (parameter, state) ∂nu) := by
        funext state
        exact (lintegral_const_mul'
          (ActualNormalCStepAngular.flux source path site full kind shape choices.1 state theta.1) _
          (ActualNormalCStepAngular.flux_ne_top source path site full kind shape choices.1
            state theta.1)).symm
      rw [same]
      exact ih (generalCutOutput_free_isFull source path (Finset.univ.erase site) full)
        choices.2 theta.2 nu hBody

/-! ## The composition -/

private theorem prepend_selectedB
    (spine : CoSpineB tree) (choices : ChoicesB spine) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (tailLaw : ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state * restrictionB spine d epsilon state ∂actualSource data wf d epsilon) =
          ∫⁻ theta, coSpineIntegralB spine choices full d epsilon theta Q
            ∂selectedAngleMeasureB spine d)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence × AngularVariables d → ℝ≥0∞)
    (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ theta, ∫⁻ state, G (state, theta) * restrictionB spine d epsilon state
        ∂actualSource data wf d epsilon ∂angularMeasure d) =
        ∫⁻ pair, coSpineIntegralB spine choices full d epsilon pair.2
          (fun state => G (state, pair.1))
          ∂(angularMeasure d).prod (selectedAngleMeasureB spine d) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ theta, ∫⁻ rest, coSpineIntegralB spine choices full d epsilon rest
          (fun state => G (state, theta)) ∂selectedAngleMeasureB spine d
          ∂angularMeasure d := by
      apply lintegral_congr
      intro theta
      exact tailLaw (fun state => G (state, theta))
        (hG.comp (f := fun state => (state, theta)) (measurable_id.prodMk measurable_const))
    _ = _ := (lintegral_prod _
      (measurable_coSpineIntegralB_parameter spine d epsilon full choices
        (hG.comp measurable_swap)).aemeasurable).symm

private theorem exists_collisionGeometryB
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    Nonempty (ActualMixedNormalAngularPrefix.CGeometry source site) := by
  obtain ⟨_port, schedule, _fixed, _unique, oriented⟩ :=
    ActualNormalCNativeFactory.exists_extreme_native_source source wf site full kind shape
      (canonicalFamily wf)
  rcases oriented with top | bottom
  · exact ⟨Sum.inl ⟨schedule, top.2.1⟩⟩
  · exact ⟨Sum.inr ⟨schedule, bottom.2.1⟩⟩

/-- **Extended co-spine composition (Propositions 8.14, 8.18 and 9.3(2)).**
For every co-spine whose kept and `{33B}` leaves satisfy their one-step laws,
geometric choices exist before the dimension, epsilon and the test such
that, in every dimension at least two and below the Case 3 thresholds, the
normalized original full source of EVERY measurable nonnegative `Q` times the
(9.23) restriction factor is the extended co-spine integral of `Q`. -/
theorem exists_compositionB_of_lawful
    (spine : CoSpineB tree) :
    LawfulB spine → ∀ (full : data.IsFull),
      ∃ (choices : ChoicesB spine) (orientations : OrientationsB spine),
      IncomingWitnessB spine choices orientations ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon → SmallB spine d epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state * restrictionB spine d epsilon state ∂actualSource data wf d epsilon) =
          ∫⁻ theta, coSpineIntegralB spine choices full d epsilon theta Q
            ∂selectedAngleMeasureB spine d := by
  induction spine with
  | leaf data wf =>
      intro _ full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ _ Q _
      simp only [selectedAngleMeasureB, coSpineIntegralB, lintegral_dirac, restrictionB, mul_one]
  | @kept data wf selection step free next ih =>
      intro lawful full
      let freeFull := generalCutOutput_free_isFull _ wf selection full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih lawful.2 freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he small Q hQ
      let R := restrictionB next d epsilon
      have hR : Measurable R := measurable_restrictionB next d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂step.kernel full d epsilon state) :=
        hQ.lintegral_kernel
      have tested : Measurable (fun state => Q state *
          R (ActualNativeKeptFreeReadback.freeReader _ wf selection d state)) :=
        hQ.mul (hR.comp (ActualNativeKeptFreeReadback.measurable_freeReader _ wf selection d))
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ state, Q state * R (ActualNativeKeptFreeReadback.freeReader _ wf selection d state)
            ∂actualSource data wf d epsilon) = _
      rw [lawful.1 full d (by omega) epsilon he _ tested]
      have inner : ∀ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
          ∫⁻ output, Q output * R (ActualNativeKeptFreeReadback.freeReader _ wf selection d output)
            ∂step.kernel full d epsilon state =
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
            ∫⁻ output, Q output ∂step.kernel full d epsilon state) * R state := by
        intro state
        rw [keptStep_lintegral_mul_freeReader step full d epsilon hQ hR state]
        ring
      simp_rw [inner]
      exact tailLaw d hd epsilon he small _ (measurable_const.mul hF)
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro lawful full
      let freeFull := generalCutOutput_free_isFull _ wf selection full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih lawful.2 freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he small Q hQ
      let R := restrictionB next d epsilon
      have hR : Measurable R := measurable_restrictionB next d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂leaf.stepKernel full d epsilon state) :=
        hQ.lintegral_kernel
      have tested : Measurable (fun state => Q state *
          R (ActualNativeKeptFreeReadback.freeReader _ wf selection d state)) :=
        hQ.mul (hR.comp (ActualNativeKeptFreeReadback.measurable_freeReader _ wf selection d))
      have reorder : (∫⁻ state, Q state * restrictionB (.thirtyThreeB selection leaf free next)
            d epsilon state ∂actualSource data wf d epsilon) =
          ∫⁻ state, (Q state *
              R (ActualNativeKeptFreeReadback.freeReader _ wf selection d state)) *
            leaf.separationFactor d epsilon (leafReader _ wf selection d state)
            ∂actualSource data wf d epsilon := by
        refine lintegral_congr fun state => ?_
        change Q state * (leaf.separationFactor d epsilon (leafReader _ wf selection d state) *
          R (ActualNativeKeptFreeReadback.freeReader _ wf selection d state)) = _
        ring
      rw [reorder, lawful.1 full d hd epsilon he small.1 _ tested]
      have inner : ∀ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
          ∫⁻ output, Q output * R (ActualNativeKeptFreeReadback.freeReader _ wf selection d output)
            ∂leaf.stepKernel full d epsilon state =
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
            ∫⁻ output, Q output ∂leaf.stepKernel full d epsilon state) * R state := by
        intro state
        have key := twoSidedStepKernel_lintegral_mul_freeReader full leaf.topEdge_fixed
          leaf.bottomEdge_fixed (leaf.kernel d epsilon) hQ hR state
        change ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (Out data wf selection false).incidence epsilon) *
            ∫⁻ output, Q output *
              R (ActualNativeKeptFreeReadback.freeReader _ wf selection d output)
              ∂twoSidedStepKernel full leaf.topEdge_fixed leaf.bottomEdge_fixed
                (leaf.kernel d epsilon) state =
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (Out data wf selection false).incidence epsilon) *
            ∫⁻ output, Q output ∂twoSidedStepKernel full leaf.topEdge_fixed leaf.bottomEdge_fixed
              (leaf.kernel d epsilon) state) * R state
        rw [key]
        ring
      simp_rw [inner]
      exact tailLaw d hd epsilon he small.2 _ (measurable_const.mul hF)
  | @normalSelect source target deletion shape free next ih =>
      intro lawful full
      let freeWF := generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨old, swapped, _, headIncoming, oneStep⟩ :=
        exists_lintegral_original_eq_angular_product_with_incoming deletion shape
          (canonicalSchedule deletion.sourceWellFormed) (canonicalSchedule deletion.targetWellFormed)
          (canonicalSchedule freeWF) (canonicalFamily deletion.sourceWellFormed)
          (canonicalFamily deletion.targetWellFormed) (canonicalFamily freeWF)
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih lawful freeFull
      refine ⟨(old, choices), (swapped, orientations), ⟨headIncoming, incoming⟩, ?_⟩
      intro d hd epsilon he small Q hQ
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let R := restrictionB next d epsilon
      have hR : Measurable R := measurable_restrictionB next d epsilon
      let reader := ActualNativeKeptFreeReadback.freeReader source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d
      have tested : Measurable (fun state => Q state * R (reader state)) :=
        hQ.mul (hR.comp (ActualNativeKeptFreeReadback.measurable_freeReader _ _ _ d))
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1 input.2 *
          Q (restore deletion old epsilon input.1 input.2)
      have hG : Measurable G :=
        (measurable_flux deletion old).mul (hQ.comp (measurable_restore deletion old epsilon))
      have step := oneStep d (by omega) epsilon he _ tested
      change (∫⁻ state, Q state * R (reader state)
          ∂actualSource source deletion.sourceWellFormed d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ theta, flux deletion old state theta *
            (Q (restore deletion old epsilon state theta) *
              R (reader (restore deletion old epsilon state theta)))
            ∂angularMeasure d ∂actualSource A freeWF d epsilon at step
      have readback := normalSelect_lintegral_mul_freeReader deletion old d epsilon Q R
      have regroup : (∫⁻ state, ∫⁻ theta, flux deletion old state theta *
            (Q (restore deletion old epsilon state theta) *
              R (reader (restore deletion old epsilon state theta)))
            ∂angularMeasure d ∂actualSource A freeWF d epsilon) =
          ∫⁻ theta, ∫⁻ state, G (state, theta) * R state
            ∂actualSource A freeWF d epsilon ∂angularMeasure d := by
        have measurableBody : Measurable (fun pair :
            Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d =>
            G pair * R pair.1) := hG.mul (hR.comp measurable_fst)
        rw [← lintegral_lintegral_swap (f := fun state theta => G (state, theta) * R state)
          measurableBody.aemeasurable]
        refine (lintegral_congr fun state => lintegral_congr fun theta => ?_).trans readback
        ring
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
          (∫⁻ state, Q state * R (reader state)
            ∂actualSource source deletion.sourceWellFormed d epsilon) = _
      rw [step, regroup, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_original_mul_surfaceScalar deletion shape d he]
      exact prepend_selectedB next choices freeFull d epsilon (tailLaw d hd epsilon he small) G hG
  | @collisionSelect source path site kind shape free next ih =>
      intro lawful full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := exists_collisionGeometryB source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih lawful freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he small Q hQ
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let R := restrictionB next d epsilon
      have hR : Measurable R := measurable_restrictionB next d epsilon
      let reader := ActualNativeKeptFreeReadback.freeReader source path
        (Finset.univ.erase site) d
      have tested : Measurable (fun state => Q state * R (reader state)) :=
        hQ.mul (hR.comp (ActualNativeKeptFreeReadback.measurable_freeReader _ _ _ d))
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => ActualNormalCStepAngular.flux source path site full kind shape geometry
          input.1 input.2 * Q (ActualNormalCStepAngular.restore source path site full kind shape
            geometry epsilon input.1 input.2)
      have hG : Measurable G :=
        (ActualNormalCStepAngular.measurable_flux source path site full kind shape geometry).mul
          (hQ.comp (ActualNormalCStepAngular.measurable_restore source path site full kind shape
            geometry epsilon))
      have step := ActualNormalCStepAngular.lintegral_original_eq_angular_free source path site
        full kind shape geometry (canonicalSchedule path) (canonicalFamily path) (by omega) he
        tested
      change (∫⁻ state, Q state * R (reader state) ∂actualSource source path d epsilon) = _ at step
      have readback := collisionSelect_lintegral_mul_freeReader source path site full kind shape
        geometry (by omega) he hQ hR
      have regroup : (∫⁻ theta, ∫⁻ state, ActualNormalCStepAngular.flux source path site full kind
            shape geometry state theta *
            (Q (ActualNormalCStepAngular.restore source path site full kind shape geometry epsilon
                state theta) *
              R (reader (ActualNormalCStepAngular.restore source path site full kind shape
                geometry epsilon state theta)))
            ∂actualSource A (generalCutOutputData_wellFormed source path
              (Finset.univ.erase site) true) d epsilon ∂angularMeasure d) =
          ∫⁻ theta, ∫⁻ state, G (state, theta) * R state
            ∂actualSource A (generalCutOutputData_wellFormed source path
              (Finset.univ.erase site) true) d epsilon ∂angularMeasure d := by
        have measurableRead : Measurable (fun pair :
            Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d =>
            ActualNormalCStepAngular.flux source path site full kind shape geometry pair.1 pair.2 *
              (Q (ActualNormalCStepAngular.restore source path site full kind shape geometry
                  epsilon pair.1 pair.2) *
                R (reader (ActualNormalCStepAngular.restore source path site full kind shape
                  geometry epsilon pair.1 pair.2)))) :=
          (ActualNormalCStepAngular.measurable_flux source path site full kind shape
            geometry).mul ((hQ.comp (ActualNormalCStepAngular.measurable_restore source path
              site full kind shape geometry epsilon)).mul
            ((hR.comp (ActualNativeKeptFreeReadback.measurable_freeReader _ _ _ d)).comp
              (ActualNormalCStepAngular.measurable_restore source path site full kind shape
                geometry epsilon)))
        have measurableBody : Measurable (fun pair :
            Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d =>
            G pair * R pair.1) := hG.mul (hR.comp measurable_fst)
        rw [lintegral_lintegral_swap (f := fun theta state =>
            ActualNormalCStepAngular.flux source path site full kind shape geometry state theta *
              (Q (ActualNormalCStepAngular.restore source path site full kind shape geometry
                  epsilon state theta) *
                R (reader (ActualNormalCStepAngular.restore source path site full kind shape
                  geometry epsilon state theta))))
            (measurableRead.comp measurable_swap).aemeasurable,
          ← lintegral_lintegral_swap (f := fun state theta => G (state, theta) * R state)
            measurableBody.aemeasurable]
        refine (lintegral_congr fun state => lintegral_congr fun theta => ?_).trans readback
        ring
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
          (∫⁻ state, Q state * R (reader state) ∂actualSource source path d epsilon) = _
      rw [step, regroup,
        ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar source path
          (Finset.univ.erase site) shape d he]
      exact prepend_selectedB next choices freeFull d epsilon (tailLaw d hd epsilon he small) G hG

/-- The same identity for EVERY schedule and presentation family of the
original full source, by the existing construction-choice independence. -/
theorem compositionB_of_lawful
    (spine : CoSpineB tree) (lawful : LawfulB spine) (full : data.IsFull) :
    ∃ (choices : ChoicesB spine) (orientations : OrientationsB spine),
      IncomingWitnessB spine choices orientations ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon → SmallB spine d epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state * restrictionB spine d epsilon state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ theta, coSpineIntegralB spine choices full d epsilon theta Q
          ∂selectedAngleMeasureB spine d := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_compositionB_of_lawful spine lawful full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he small schedule presentations Q hQ
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he small Q hQ

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
