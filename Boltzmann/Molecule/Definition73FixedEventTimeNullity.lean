module

public import Boltzmann.Molecule.Definition73RegularClockCoordinates
public import Boltzmann.Molecule.Definition73ResidualDiracTimeEventMass
public import Boltzmann.Molecule.Definition73RegularJointScheduleIndependence
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fixed-event-time nullity from actual regular clock covariance

Locked source: arXiv:2408.07818v3, Definition 7.3, equation (7.5),
Proposition 7.5 and Remark 7.6, printed pages 64--67. For an actual atom
and a fixed real time, the bottom data admitting a COMPLETE regular state
with that event time have zero ordinary all-bottom phase volume.

The proof uses the genuine simultaneous clock equivalences, not an
ambient-time null set pulled back through a singular conditional measure.
For each fixed bottom tuple, the set of clock shifts reaching the event
is subsingleton: unshifting two complete regular witnesses gives the same
bottom and hence the same state by the already proved uniqueness theorem.
Its real-shift measure is zero. Product-measure sections and the actual
bottom-volume-preserving clock shear then give zero bottom volume.

No complete extension, probability normalization, derivative, exceptional
set or physical trajectory is assumed. All real diameters, dimensions,
actual bottom ends including empty ends, and original C/O predicates are
retained. A supplied atom is required only to name the event coordinate.
Countably many fixed times are also null by their actual union, without
exchanging the complete-state witness with atomwise existential choices.

This is a regular-event statement. It neither identifies the physical
molecule indicator nor establishes absence of grazing or equality-time
ties between unrelated atoms. The common clock shift does not preserve
the numerical layer windows, and no such invariance is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem bottomRestriction_clockOrigin_symm
    (origin : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73BottomEndPhaseRestriction
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state).1 =
      (definition73BottomClockOriginMeasurableEquiv origin).symm
        (definition73BottomEndPhaseRestriction state.1) := by
  apply (definition73BottomClockOriginMeasurableEquiv origin).injective
  rw [← definition73BottomEndPhaseRestriction_clockOrigin,
    MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]

private theorem regularContact_clockOrigin_symm
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hstate : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom : M.Atom,
      (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
    epsilon origin ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state)).mp
  simpa only [MeasurableEquiv.apply_symm_apply] using hstate atom

namespace RawIncidence.Definition73AtomLinearization

attribute [local instance 2000] Fintype.ofFinite

/-- A specified actual atom occurring at a fixed real time is a null
event in ordinary all-bottom volume, for complete regular extensions. -/
theorem volume_definition73RegularTimeExtensionBottomSet_fixedTime
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : M.Atom) (time : ℝ) :
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
        (definition73RegularTimeExtensionBottomSet presentations epsilon
          {times : Definition73RealAtomTimes M | times atom = time}) = 0 := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let event : Set (Definition73BottomEndPhaseConfiguration d M) :=
    definition73RegularTimeExtensionBottomSet presentations epsilon
      {times : Definition73RealAtomTimes M | times atom = time}
  have hevent : MeasurableSet event :=
    schedule.measurableSet_definition73RegularTimeExtensionBottomSet
      hpath presentations epsilon _
      (measurableSet_eq_fun (measurable_pi_apply atom) measurable_const)
  let shiftedEvent : Set (Definition73BottomEndPhaseConfiguration d M × ℝ) :=
    {input | definition73BottomClockOriginMeasurableEquiv input.2 input.1 ∈ event}
  have hshiftedEvent : MeasurableSet shiftedEvent :=
    hevent.preimage (measurable_definition73BottomClockOrigin_joint.comp measurable_swap)
  have hsection : ∀ bottom : Definition73BottomEndPhaseConfiguration d M,
      (Prod.mk bottom ⁻¹' shiftedEvent).Subsingleton := by
    intro bottom firstOrigin hfirst secondOrigin hsecond
    change definition73BottomClockOriginMeasurableEquiv firstOrigin bottom ∈ event at hfirst
    change definition73BottomClockOriginMeasurableEquiv secondOrigin bottom ∈ event at hsecond
    obtain ⟨first, hfirstBottom, hfirstRegular, hfirstTime⟩ := hfirst
    obtain ⟨second, hsecondBottom, hsecondRegular, hsecondTime⟩ := hsecond
    have hfirstUnshiftBottom : definition73BottomEndPhaseRestriction
        ((definition73AllEdgeClockOriginMeasurableEquiv firstOrigin).symm first).1 =
        bottom := by
      rw [bottomRestriction_clockOrigin_symm, hfirstBottom,
        MeasurableEquiv.symm_apply_apply]
    have hsecondUnshiftBottom : definition73BottomEndPhaseRestriction
        ((definition73AllEdgeClockOriginMeasurableEquiv secondOrigin).symm second).1 =
        bottom := by
      rw [bottomRestriction_clockOrigin_symm, hsecondBottom,
        MeasurableEquiv.symm_apply_apply]
    have heq := schedule.eq_of_regularContact_of_bottomEndPhase_eq
      hpath presentations epsilon (hfirstUnshiftBottom.trans hsecondUnshiftBottom.symm)
      (regularContact_clockOrigin_symm presentations epsilon firstOrigin first hfirstRegular)
      (regularContact_clockOrigin_symm presentations epsilon secondOrigin second hsecondRegular)
    have htimes := congrArg
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦ state.2 atom) heq
    change first.2 atom - firstOrigin = second.2 atom - secondOrigin at htimes
    change first.2 atom = time at hfirstTime
    change second.2 atom = time at hsecondTime
    rw [hfirstTime, hsecondTime] at htimes
    linarith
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
      ((definition73BottomClockOriginMeasurableEquiv origin) ⁻¹' event) = 0 at horigin
  rw [(measurePreserving_definition73BottomClockOriginMeasurableEquiv origin).measure_preimage
    hevent.nullMeasurableSet] at horigin
  exact horigin

/-- Countably many prescribed values of one actual event time remain null
in all-bottom volume. The complete regular witness is preserved literally. -/
theorem volume_definition73RegularTimeExtensionBottomSet_countableTimes
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : M.Atom) (times : Set ℝ) (htimes : times.Countable) :
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
        (definition73RegularTimeExtensionBottomSet presentations epsilon
          {storedTimes : Definition73RealAtomTimes M | storedTimes atom ∈ times}) = 0 := by
  have hsubset : definition73RegularTimeExtensionBottomSet
      (d := d) presentations epsilon
        {storedTimes : Definition73RealAtomTimes M | storedTimes atom ∈ times} ⊆
      ⋃ time ∈ times, definition73RegularTimeExtensionBottomSet presentations epsilon
        {storedTimes : Definition73RealAtomTimes M | storedTimes atom = time} := by
    rintro bottom ⟨state, hbottom, hregular, htime⟩
    exact Set.mem_iUnion.mpr ⟨state.2 atom,
      Set.mem_iUnion.mpr ⟨htime, state, hbottom, hregular, rfl⟩⟩
  apply measure_mono_null hsubset
  exact (measure_biUnion_null_iff htimes).mpr fun time _ ↦
    schedule.volume_definition73RegularTimeExtensionBottomSet_fixedTime
      hpath presentations epsilon atom time

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
