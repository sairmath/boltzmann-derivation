module

public import Boltzmann.Molecule.MixedFixedRootCompositionSteps

/-!
# Co-spine composition by induction over the actual cut tree

Locked arXiv:2408.07818v3, the induction in the proof of Proposition 8.18
(printed p. 74) on a co-spine: each cut is Proposition 8.14 for the full
current source, with the fixed leaf integrated innermost at the copied
boundary of the SAME free state. Selected normal `{3}` leaves use the
existing angular source identities and contribute independent angular
variables (the reordering behind (9.66), printed p. 87).

`exists_composition_of_keptLawful` proves the co-spine identity for every
co-spine whose kept leaves satisfy `KeptStepLaw`. This is a per-leaf
producer obligation, never the whole identity: it is discharged here for
the four existing kinds (`keptLawful_of_existingKinds`), and by the
separate producer files for the two new kinds. `statement_of_keptStepLaws`
assembles `MixedFixedRootCompositionStatement` from the leaf laws.

Not claimed: the leaf laws of the two new kinds (separate producers),
sources with fixed roots (Section 14.3), cut trees that are not co-spines,
or any quantitative estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition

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

private theorem measurable_weighted_step_parameter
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

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Joint external-parameter and angle measurability of the co-spine
integral, through the SAME dependent kept kernels and selected continuations. -/
theorem measurable_coSpineIntegral_parameter
    (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices spine)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles spine d =>
        coSpineIntegral spine choices full d epsilon input.2
          (fun state => H (input.1, state))) := by
  induction spine with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      exact measurable_const.mul
        ((hH.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst)
  | @kept data wf selection step free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices
        (measurable_weighted_step_parameter _ (step.kernel full d epsilon) hH)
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
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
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
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- At every angle tuple, an independent s-finite parameter integral
commutes with the SAME dependent co-spine integral. -/
theorem coSpineIntegral_lintegral
    (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices spine) (theta : Angles spine d)
      {Theta : Type*} [MeasurableSpace Theta] (nu : Measure Theta) [SFinite nu]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      coSpineIntegral spine choices full d epsilon theta
          (fun state => ∫⁻ parameter, H (parameter, state) ∂nu) =
        ∫⁻ parameter, coSpineIntegral spine choices full d epsilon theta
          (fun state => H (parameter, state)) ∂nu := by
  induction spine with
  | @leaf data wf =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [coSpineIntegral]
      rw [lintegral_lintegral_swap (f := fun output parameter => H (parameter, output))
        (hH.comp measurable_swap).aemeasurable]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  | @kept data wf selection step free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [coSpineIntegral]
      simp_rw [weighted_step_lintegral _ ENNReal.ofReal_ne_top (step.kernel full d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices theta nu
        (measurable_weighted_step_parameter _ (step.kernel full d epsilon) hH)
  | @normalSelect source target deletion shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [coSpineIntegral]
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
      dsimp only [coSpineIntegral]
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

/-- Every kept leaf of the co-spine satisfies its normalized one-step law.
This is a conjunction of per-leaf producer obligations only. -/
def KeptLawful {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : Prop :=
  match spine with
  | .leaf _ _ => True
  | .kept _ step _ next => KeptStepLaw step ∧ KeptLawful next
  | .normalSelect _ _ _ next => KeptLawful next
  | .collisionSelect _ _ _ _ _ next => KeptLawful next

/-- The four existing leaf kinds, as opposed to the two new ones. -/
def KeptStep.IsExisting {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection) : Prop :=
  match step with
  | .normalThree _ _ => True
  | .sameSideTwo _ _ _ => True
  | .mixedTwo _ _ _ _ _ _ _ _ => True
  | .normalC _ _ _ _ => True
  | .twoC _ _ _ _ _ => False
  | .isolated _ _ => False

/-- A co-spine whose kept leaves are all of the four existing kinds. -/
def ExistingKinds {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : Prop :=
  match spine with
  | .leaf _ _ => True
  | .kept _ step _ next => step.IsExisting ∧ ExistingKinds next
  | .normalSelect _ _ _ next => ExistingKinds next
  | .collisionSelect _ _ _ _ _ next => ExistingKinds next

/-- The existing kinds satisfy their leaf laws (file `…Steps`). -/
theorem keptStepLaw_of_isExisting {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (existing : step.IsExisting) : KeptStepLaw step := by
  cases step with
  | normalThree deletion shape => exact keptStepLaw_normalThree deletion shape
  | sameSideTwo deletion shape sameSide => exact keptStepLaw_sameSideTwo deletion shape sameSide
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      exact keptStepLaw_mixedTwo deletion shape upper lower upperSide lowerSide
        upperFixed lowerFixed
  | normalC site kind shape geometry => exact keptStepLaw_normalC site kind shape geometry
  | twoC site kind shape side sideShape => exact existing.elim
  | isolated selection unaffected => exact existing.elim

theorem keptLawful_of_existingKinds (spine : CoSpine tree) (existing : ExistingKinds spine) :
    KeptLawful spine := by
  induction spine with
  | leaf _ _ => trivial
  | kept selection step free next ih =>
      exact ⟨keptStepLaw_of_isExisting step existing.1, ih existing.2⟩
  | normalSelect deletion shape free next ih => exact ih existing
  | collisionSelect path site kind shape free next ih => exact ih existing

theorem keptLawful_of_keptStepLaws
    (laws : ∀ {data : MoleculeData} {wf : data.WellFormed}
      {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection),
      KeptStepLaw step)
    (spine : CoSpine tree) : KeptLawful spine := by
  induction spine with
  | leaf _ _ => trivial
  | kept selection step free next ih => exact ⟨laws step, ih⟩
  | normalSelect deletion shape free next ih => exact ih
  | collisionSelect path site kind shape free next ih => exact ih

private theorem prepend_selected
    (spine : CoSpine tree) (choices : Choices spine) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (tailLaw : ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
          ∫⁻ theta, coSpineIntegral spine choices full d epsilon theta Q
            ∂selectedAngleMeasure spine d)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence × AngularVariables d → ℝ≥0∞)
    (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ theta, ∫⁻ state, G (state, theta) ∂actualSource data wf d epsilon ∂angularMeasure d) =
        ∫⁻ pair, coSpineIntegral spine choices full d epsilon pair.2
          (fun state => G (state, pair.1))
          ∂(angularMeasure d).prod (selectedAngleMeasure spine d) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ theta, ∫⁻ rest, coSpineIntegral spine choices full d epsilon rest
          (fun state => G (state, theta)) ∂selectedAngleMeasure spine d
          ∂angularMeasure d := by
      apply lintegral_congr
      intro theta
      exact tailLaw (fun state => G (state, theta))
        (hG.comp (f := fun state => (state, theta)) (measurable_id.prodMk measurable_const))
    _ = _ := (lintegral_prod _
      (measurable_coSpineIntegral_parameter spine d epsilon full choices
        (hG.comp measurable_swap)).aemeasurable).symm

private theorem exists_collisionGeometry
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

/-- **Co-spine composition (Propositions 8.14 and 8.18).** For every co-spine
whose kept leaves satisfy their one-step laws, geometric choices exist before
the dimension, epsilon and the test such that the normalized original full
source of EVERY measurable nonnegative `Q` is the co-spine integral. -/
theorem exists_composition_of_keptLawful
    (spine : CoSpine tree) :
    KeptLawful spine → ∀ (full : data.IsFull),
      ∃ (choices : Choices spine) (orientations : Orientations spine),
      IncomingWitness spine choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
          ∫⁻ theta, coSpineIntegral spine choices full d epsilon theta Q
            ∂selectedAngleMeasure spine d := by
  induction spine with
  | leaf data wf =>
      intro _ full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ Q _
      simp only [selectedAngleMeasure, coSpineIntegral, lintegral_dirac]
  | @kept data wf selection step free next ih =>
      intro lawful full
      let freeFull := generalCutOutput_free_isFull _ wf selection full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih lawful.2 freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let K := step.kernel full d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂K state) := hQ.lintegral_kernel
      rw [lawful.1 full d hd epsilon he Q hQ]
      exact tailLaw d hd epsilon he _ (measurable_const.mul hF)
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
      intro d hd epsilon he Q hQ
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1 input.2 *
          Q (restore deletion old epsilon input.1 input.2)
      have hG : Measurable G :=
        (measurable_flux deletion old).mul (hQ.comp (measurable_restore deletion old epsilon))
      have step := oneStep d hd epsilon he Q hQ
      change (∫⁻ state, Q state ∂actualSource source deletion.sourceWellFormed d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ theta, G (state, theta) ∂angularMeasure d ∂actualSource A freeWF d epsilon at step
      rw [step, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_original_mul_surfaceScalar deletion shape d he,
        lintegral_lintegral_swap hG.aemeasurable]
      exact prepend_selected next choices freeFull d epsilon (tailLaw d hd epsilon he) G hG
  | @collisionSelect source path site kind shape free next ih =>
      intro lawful full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := exists_collisionGeometry source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih lawful freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => ActualNormalCStepAngular.flux source path site full kind shape geometry
          input.1 input.2 * Q (ActualNormalCStepAngular.restore source path site full kind shape
            geometry epsilon input.1 input.2)
      have hG : Measurable G :=
        (ActualNormalCStepAngular.measurable_flux source path site full kind shape geometry).mul
          (hQ.comp (ActualNormalCStepAngular.measurable_restore source path site full kind shape
            geometry epsilon))
      have step := ActualNormalCStepAngular.lintegral_original_eq_angular_free source path site
        full kind shape geometry (canonicalSchedule path) (canonicalFamily path) hd he hQ
      change (∫⁻ state, Q state ∂actualSource source path d epsilon) = _ at step
      rw [step,
        ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar source path
          (Finset.univ.erase site) shape d he]
      exact prepend_selected next choices freeFull d epsilon (tailLaw d hd epsilon he) G hG

/-- The same identity for EVERY schedule and presentation family of the
original full source, by the existing construction-choice independence. -/
theorem composition_of_keptLawful
    (spine : CoSpine tree) (lawful : KeptLawful spine) (full : data.IsFull) :
    ∃ (choices : Choices spine) (orientations : Orientations spine),
      IncomingWitness spine choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ theta, coSpineIntegral spine choices full d epsilon theta Q
          ∂selectedAngleMeasure spine d := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_composition_of_keptLawful spine lawful full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he schedule presentations Q hQ
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he Q hQ

/-- **Unconditional composition on existing-kind co-spines.** -/
theorem composition_of_existingKinds
    (spine : CoSpine tree) (existing : ExistingKinds spine) (full : data.IsFull) :
    ∃ (choices : Choices spine) (orientations : Orientations spine),
      IncomingWitness spine choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ theta, coSpineIntegral spine choices full d epsilon theta Q
          ∂selectedAngleMeasure spine d :=
  composition_of_keptLawful spine (keptLawful_of_existingKinds spine existing) full

/-- Assembly of the target from the per-leaf laws. The leaf laws are named
producer obligations (existing kinds: proved; new kinds: separate files). -/
theorem statement_of_keptStepLaws
    (laws : ∀ {data : MoleculeData} {wf : data.WellFormed}
      {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection),
      KeptStepLaw step) :
    MixedFixedRootCompositionStatement := by
  intro data wf tree spine full
  exact composition_of_keptLawful spine (keptLawful_of_keptStepLaws laws spine) full

end

end Boltzmann.Molecule.MixedFixedRootComposition
