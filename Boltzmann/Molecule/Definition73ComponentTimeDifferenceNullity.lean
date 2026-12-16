module

public import Boltzmann.Molecule.Definition73ComponentClockCoordinates
public import Boltzmann.Molecule.Definition73FixedEventTimeNullity

/-!
# Fixed time differences between distinct complete components

Locked source: arXiv:2408.07818v3, Definition 7.3, Proposition 7.5 and
Remark 7.6, printed pages 64--67. The event is existence of one COMPLETE
regular state on the original all-edge/time carrier with a specified
difference between two atom times. Distinctness is required of the actual
complete molecule components, not merely of the two atom labels.

Only the first component is clock-shifted. Unshifting two event witnesses
gives complete regular states with the same actual bottom, so their proved
uniqueness forces equality of the shift parameters. Every real-shift
section is therefore subsingleton. Fubini and the exact ordinary-bottom
volume-preserving component clock give the claimed bottom-null event.
This does not replace a singular conditional measure by ambient volume.

The excluded difference, or countable set of differences, is fixed BEFORE
the almost-everywhere statement. One bottom-null exceptional set then
controls every complete matching regular state and every eligible atom
pair. Taking the excluded set to be {0} excludes cross-component ties.
Same-component ties, grazing, physical realization, initial-link weights
and layer-domain invariance are not claimed. All real diameters, dimensions
and actual bottom ends, including empty ends, remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem bottomComponentClock_apply (origins : M.MoleculeComponent → ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (edge : M.BottomEnd) :
    (definition73BottomComponentClockMeasurableEquiv (M := M) (d := d) origins bottom) edge =
      Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge.1)) (bottom edge) := rfl

private theorem measurable_bottomComponentPulse (chosen : M.MoleculeComponent) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M × ℝ ↦
      definition73BottomComponentClockMeasurableEquiv (M := M) (d := d)
        (fun component ↦ if component = chosen then input.2 else 0) input.1) := by
  apply Measurable.of_eval
  intro edge
  simp_rw [bottomComponentClock_apply]
  by_cases hcomponent : M.moleculeComponentOfEdge edge.1 = chosen
  · simp only [ite_eq_left hcomponent]
    unfold Kinetic.freeTransport
    fun_prop
  · simp only [ite_eq_right hcomponent]
    simp only [neg_zero, Kinetic.freeTransport_zero]
    exact (measurable_pi_apply edge).comp measurable_fst

private theorem bottomRestriction_componentClock_symm
    (hbottom : M.AtomsHaveTwoBottomPorts) (origins : M.MoleculeComponent → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73BottomEndPhaseRestriction
        ((definition73AllEdgeComponentClockMeasurableEquiv hbottom origins).symm state).1 =
      (definition73BottomComponentClockMeasurableEquiv (M := M) (d := d) origins).symm
        (definition73BottomEndPhaseRestriction state.1) := by
  apply (definition73BottomComponentClockMeasurableEquiv (M := M) (d := d) origins).injective
  rw [← definition73BottomEndPhaseRestriction_componentClock hbottom origins,
    MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]

private theorem regularContact_componentClock_symm
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (origins : M.MoleculeComponent → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hstate : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom : M.Atom,
      (definition73AllEdgeComponentClockMeasurableEquiv hbottom origins).symm state ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  apply ((presentations atom).definition73RegularContactStateSet_componentClock_iff
    hbottom epsilon origins
    ((definition73AllEdgeComponentClockMeasurableEquiv hbottom origins).symm state)).mp
  simpa only [MeasurableEquiv.apply_symm_apply] using hstate atom

namespace RawIncidence.Definition73AtomLinearization

attribute [local instance 2000] Fintype.ofFinite

private theorem componentTimeDifference_shiftSection_subsingleton
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (firstAtom secondAtom : M.Atom) (difference : ℝ)
    (origins : ℝ → M.MoleculeComponent → ℝ)
    (hfirstOrigin : ∀ origin, origins origin (M.moleculeComponentOfAtom hbottom firstAtom) = origin)
    (hsecondOrigin : ∀ origin, origins origin (M.moleculeComponentOfAtom hbottom secondAtom) = 0) :
    ∀ bottom : Definition73BottomEndPhaseConfiguration d M,
      {origin : ℝ | definition73BottomComponentClockMeasurableEquiv (M := M) (d := d) (origins origin) bottom ∈
        definition73RegularTimeExtensionBottomSet presentations epsilon
          {times | times firstAtom - times secondAtom = difference}}.Subsingleton := by
  let event : Set (Definition73BottomEndPhaseConfiguration d M) :=
    definition73RegularTimeExtensionBottomSet presentations epsilon
      {times : Definition73RealAtomTimes M | times firstAtom - times secondAtom = difference}
  intro bottom firstOrigin hfirst secondOrigin hsecond
  change definition73BottomComponentClockMeasurableEquiv
    (origins firstOrigin) bottom ∈ event at hfirst
  change definition73BottomComponentClockMeasurableEquiv
    (origins secondOrigin) bottom ∈ event at hsecond
  obtain ⟨first, hfirstBottom, hfirstRegular, hfirstTime⟩ := hfirst
  obtain ⟨second, hsecondBottom, hsecondRegular, hsecondTime⟩ := hsecond
  have hfirstUnshiftBottom : definition73BottomEndPhaseRestriction
      ((definition73AllEdgeComponentClockMeasurableEquiv hbottom
        (origins firstOrigin)).symm first).1 = bottom := by
    rw [bottomRestriction_componentClock_symm, hfirstBottom,
      MeasurableEquiv.symm_apply_apply]
  have hsecondUnshiftBottom : definition73BottomEndPhaseRestriction
      ((definition73AllEdgeComponentClockMeasurableEquiv hbottom
        (origins secondOrigin)).symm second).1 = bottom := by
    rw [bottomRestriction_componentClock_symm, hsecondBottom,
      MeasurableEquiv.symm_apply_apply]
  have heq := schedule.eq_of_regularContact_of_bottomEndPhase_eq
    hpath presentations epsilon (hfirstUnshiftBottom.trans hsecondUnshiftBottom.symm)
    (regularContact_componentClock_symm hbottom presentations epsilon
      (origins firstOrigin) first hfirstRegular)
    (regularContact_componentClock_symm hbottom presentations epsilon
      (origins secondOrigin) second hsecondRegular)
  have htimes := congrArg
    (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
      state.2 firstAtom - state.2 secondAtom) heq
  change
    (first.2 firstAtom - origins firstOrigin (M.moleculeComponentOfAtom hbottom firstAtom)) -
        (first.2 secondAtom - origins firstOrigin
          (M.moleculeComponentOfAtom hbottom secondAtom)) =
      (second.2 firstAtom - origins secondOrigin
          (M.moleculeComponentOfAtom hbottom firstAtom)) -
        (second.2 secondAtom - origins secondOrigin
          (M.moleculeComponentOfAtom hbottom secondAtom)) at htimes
  simp only [hfirstOrigin, hsecondOrigin, sub_zero] at htimes
  change first.2 firstAtom - first.2 secondAtom = difference at hfirstTime
  change second.2 firstAtom - second.2 secondAtom = difference at hsecondTime
  linarith


/-- A fixed real difference between atom times in distinct actual complete
components is null in ordinary all-bottom volume. -/
theorem volume_definition73RegularTimeExtensionBottomSet_fixedDifference
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (firstAtom secondAtom : M.Atom)
    (hcomponents : M.moleculeComponentOfAtom hbottom firstAtom ≠
      M.moleculeComponentOfAtom hbottom secondAtom) (difference : ℝ) :
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
        (definition73RegularTimeExtensionBottomSet presentations epsilon
          {times : Definition73RealAtomTimes M |
            times firstAtom - times secondAtom = difference}) = 0 := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let origins : ℝ → M.MoleculeComponent → ℝ := fun origin component ↦
    if component = M.moleculeComponentOfAtom hbottom firstAtom then origin else 0
  let event : Set (Definition73BottomEndPhaseConfiguration d M) :=
    definition73RegularTimeExtensionBottomSet presentations epsilon
      {times : Definition73RealAtomTimes M | times firstAtom - times secondAtom = difference}
  have hevent : MeasurableSet event :=
    schedule.measurableSet_definition73RegularTimeExtensionBottomSet
      hpath presentations epsilon _
      (measurableSet_eq_fun
        ((measurable_pi_apply firstAtom).sub (measurable_pi_apply secondAtom)) measurable_const)
  let shiftedEvent : Set (Definition73BottomEndPhaseConfiguration d M × ℝ) :=
    {input | definition73BottomComponentClockMeasurableEquiv (M := M) (d := d) (origins input.2) input.1 ∈ event}
  have hshiftedMap : Measurable (fun input :
      Definition73BottomEndPhaseConfiguration d M × ℝ ↦
        definition73BottomComponentClockMeasurableEquiv (M := M) (d := d)
          (origins input.2) input.1) :=
    measurable_bottomComponentPulse (M := M) (d := d)
      (M.moleculeComponentOfAtom hbottom firstAtom)
  have hshiftedEvent : MeasurableSet shiftedEvent := hevent.preimage hshiftedMap
  have hsection : ∀ bottom : Definition73BottomEndPhaseConfiguration d M,
      (Prod.mk bottom ⁻¹' shiftedEvent).Subsingleton :=
    componentTimeDifference_shiftSection_subsingleton schedule hpath hbottom presentations
      epsilon firstAtom secondAtom difference origins
      (fun _ ↦ ite_eq_left rfl)
      (fun _ ↦ ite_eq_right hcomponents.symm)
  have hproduct :
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (volume : Measure ℝ)) shiftedEvent = 0 :=
    Measure.measure_prod_null_of_ae_null hshiftedEvent
      (Filter.Eventually.of_forall fun bottom ↦ (hsection bottom).measure_zero volume)
  rw [Measure.prod_apply_symm hshiftedEvent] at hproduct
  have hzero : ∀ᵐ origin : ℝ ∂volume,
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
        ((fun bottom ↦ (bottom, origin)) ⁻¹' shiftedEvent) = 0 :=
    (lintegral_eq_zero_iff
      (measurable_measure_prodMk_right
        (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
        hshiftedEvent)).mp hproduct
  obtain ⟨origin, horigin⟩ := hzero.exists
  change (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
      ((definition73BottomComponentClockMeasurableEquiv (M := M) (d := d) (origins origin)) ⁻¹' event) = 0 at horigin
  rw [(measurePreserving_definition73BottomComponentClockMeasurableEquiv (M := M) (d := d)
    (origins origin)).measure_preimage hevent.nullMeasurableSet] at horigin
  exact horigin

/-- A fixed countable set of differences remains null for a pair in
distinct complete components, keeping one complete-state witness. -/
theorem volume_definition73RegularTimeExtensionBottomSet_countableDifferences
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (firstAtom secondAtom : M.Atom)
    (hcomponents : M.moleculeComponentOfAtom hbottom firstAtom ≠
      M.moleculeComponentOfAtom hbottom secondAtom)
    (differences : Set ℝ) (hdifferences : differences.Countable) :
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
        (definition73RegularTimeExtensionBottomSet presentations epsilon
          {times : Definition73RealAtomTimes M |
            times firstAtom - times secondAtom ∈ differences}) = 0 := by
  have hsubset : definition73RegularTimeExtensionBottomSet (d := d) presentations epsilon
      {times | times firstAtom - times secondAtom ∈ differences} ⊆
      ⋃ difference ∈ differences, definition73RegularTimeExtensionBottomSet presentations epsilon
        {times | times firstAtom - times secondAtom = difference} := by
    rintro bottom ⟨state, hboundary, hregular, hdifference⟩
    exact Set.mem_iUnion.mpr ⟨state.2 firstAtom - state.2 secondAtom,
      Set.mem_iUnion.mpr ⟨hdifference, state, hboundary, hregular, rfl⟩⟩
  apply measure_mono_null hsubset
  exact (measure_biUnion_null_iff hdifferences).mpr fun difference _ ↦
    schedule.volume_definition73RegularTimeExtensionBottomSet_fixedDifference
      hpath hbottom presentations epsilon firstAtom secondAtom hcomponents difference

/-- One almost-everywhere bottom condition excludes a FIXED countable set
of differences for every complete regular state and every cross-component
atom pair. No almost-everywhere intersection over real differences occurs. -/
theorem ae_regularContact_avoids_componentTimeDifferences
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (differences : Set ℝ) (hdifferences : differences.Countable) :
    ∀ᵐ bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)),
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom →
          (∀ atom : M.Atom,
            state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
          ∀ firstAtom secondAtom : M.Atom,
            M.moleculeComponentOfAtom hbottom firstAtom ≠
                M.moleculeComponentOfAtom hbottom secondAtom →
              state.2 firstAtom - state.2 secondAtom ∉ differences := by
  have hperPair : ∀ firstAtom secondAtom : M.Atom,
      ∀ᵐ bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)),
        M.moleculeComponentOfAtom hbottom firstAtom ≠
            M.moleculeComponentOfAtom hbottom secondAtom →
          bottom ∉ definition73RegularTimeExtensionBottomSet presentations epsilon
            {times | times firstAtom - times secondAtom ∈ differences} := by
    intro firstAtom secondAtom
    by_cases hcomponents : M.moleculeComponentOfAtom hbottom firstAtom ≠
        M.moleculeComponentOfAtom hbottom secondAtom
    · have hnull := schedule.volume_definition73RegularTimeExtensionBottomSet_countableDifferences
        (d := d) hpath hbottom presentations epsilon firstAtom secondAtom
        hcomponents differences hdifferences
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with bottom hnot
      exact fun _ ↦ hnot
    · exact Filter.Eventually.of_forall fun _ h ↦ (hcomponents h).elim
  have hsimultaneous := ae_all_iff.mpr fun firstAtom ↦ ae_all_iff.mpr (hperPair firstAtom)
  filter_upwards [hsimultaneous] with bottom hgood
  intro state hboundary hregular firstAtom secondAtom hcomponents hdifference
  exact hgood firstAtom secondAtom hcomponents ⟨state, hboundary, hregular, hdifference⟩

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
