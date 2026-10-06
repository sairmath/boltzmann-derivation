module

public import Boltzmann.Molecule.Definition75SmallestAtomTimeBridge
public import Boltzmann.Molecule.Definition75SmallestAtomPhaseBridge

/-!
# Proposition 7.5: combined original-source phase and time coordinates

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the variables fixed before equation (7.14).

The exact source non-bottom phases and real atom times split into a head
block containing the removed atom's time and its two actual upper phases,
and a tail block on the actual deletion target. The original removed atom
may have either kind; the structural retag is explicit in the dependencies.
The combined chart preserves literal product Lebesgue volume. Its closed
time domain becomes a head-dependent tail domain with lower endpoint equal
to the removed atom's time.

Only ordinary nonnegative Lebesgue integrals are reindexed. No singular
kernel factorization, strict-endpoint replacement, removed-atom collision
formula, trajectory-indicator recursion, or Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set RawIncidence
open scoped ENNReal

noncomputable section

/-- The literal phase-time integration carrier in (7.13), with all bottom
phase variables treated as parameters. -/
abbrev Definition75IntegrationPhaseTimeConfiguration (d : ℕ) (M : RawIncidence) :=
  Definition75IntegrationPhaseConfiguration d M × Definition73RealAtomTimes M

/-- Literal integration-phase volume times literal real atom-time volume. -/
def definition75IntegrationPhaseTimeVolume (d : ℕ) (M : RawIncidence) :
    Measure (Definition75IntegrationPhaseTimeConfiguration d M) :=
  (volume : Measure (Definition75IntegrationPhaseConfiguration d M)).prod
    (definition73RealAtomTimeLebesgueVolume M)

/-- One real head time and the two upper phase coordinates, in that order. -/
def definition75HeadPhaseVolume (d : ℕ) :
    Measure (ℝ × (Fin 2 → Boltzmann.PhasePoint d)) :=
  (volume : Measure ℝ).prod (volume : Measure (Fin 2 → Boltzmann.PhasePoint d))

/-- The named joint measure is exactly the actual integration phase volume
times Definition 7.3's real atom-time volume. -/
theorem definition75IntegrationPhaseTimeVolume_eq_prod (d : ℕ) (M : RawIncidence) :
    definition75IntegrationPhaseTimeVolume d M =
      (volume : Measure (Definition75IntegrationPhaseConfiguration d M)).prod
        (definition73RealAtomTimeLebesgueVolume M) := rfl

/-- The named head measure keeps one real time and the literal finite
product of the two upper phase volumes, with no additional factor. -/
theorem definition75HeadPhaseVolume_eq_prod (d : ℕ) :
    definition75HeadPhaseVolume d = (volume : Measure ℝ).prod
      (volume : Measure (Fin 2 → Boltzmann.PhasePoint d)) := rfl

private def phaseTimeRegroup (A B C D : Type*)
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] :
    ((A × B) × (C × D)) ≃ᵐ ((C × A) × (B × D)) where
  toFun pair := ((pair.2.1, pair.1.1), (pair.1.2, pair.2.2))
  invFun pair := ((pair.1.2, pair.2.1), (pair.1.1, pair.2.2))
  left_inv pair := by cases pair; rfl
  right_inv pair := by cases pair; rfl
  measurable_toFun := by
    change Measurable (fun pair : ((A × B) × (C × D)) ↦
      ((pair.2.1, pair.1.1), (pair.1.2, pair.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun pair : ((C × A) × (B × D)) ↦
      ((pair.1.2, pair.2.1), (pair.1.1, pair.2.2)))
    fun_prop

private theorem measurePreserving_phaseTimeRegroup (A B C D : Type*)
    [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)] :
    MeasurePreserving (phaseTimeRegroup A B C D) := by
  have h1 := volume_preserving_prodAssoc (α₁ := A) (β₁ := B) (γ₁ := C × D)
  have h2 := (MeasurePreserving.id (volume : Measure A)).prod
    (volume_preserving_prodAssoc (α₁ := B) (β₁ := C) (γ₁ := D)).symm
  have h3 := (MeasurePreserving.id (volume : Measure A)).prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure B))
      (ν := (volume : Measure C))).prod
        (MeasurePreserving.id (volume : Measure D)))
  have h4 := (MeasurePreserving.id (volume : Measure A)).prod
    (volume_preserving_prodAssoc (α₁ := C) (β₁ := B) (γ₁ := D))
  have h5 := (volume_preserving_prodAssoc
    (α₁ := A) (β₁ := C) (γ₁ := B × D)).symm
  have h6 := (Measure.measurePreserving_swap (μ := (volume : Measure A))
    (ν := (volume : Measure C))).prod
      (MeasurePreserving.id (volume : Measure (B × D)))
  refine (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))).congr
    (phaseTimeRegroup A B C D).measurable ?_
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

private theorem integrationPhaseVolume_sigmaFinite (d : ℕ) (M : RawIncidence) :
    SigmaFinite (volume : Measure (Definition75IntegrationPhaseConfiguration d M)) := by
  change SigmaFinite (Measure.pi (fun _ : Definition75IntegrationEdge M ↦
    (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite (fun _ : Definition75IntegrationEdge M ↦
    (volume : Measure (Boltzmann.PhasePoint d)))

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- Joint original-source coordinates, with the removed time and two upper
phases first and the actual target phase-time configuration second. -/
def phaseTimesHeadTailMeasurableEquiv (d : ℕ) :
    Definition75IntegrationPhaseTimeConfiguration d source.incidence ≃ᵐ
      (ℝ × (Fin 2 → Boltzmann.PhasePoint d)) ×
        Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence :=
  (MeasurableEquiv.prodCongr (input.nonBottomPhaseMeasurableEquiv d)
    input.realAtomTimesHeadTailMeasurableEquiv).trans
      (phaseTimeRegroup (Fin 2 → Boltzmann.PhasePoint d)
        (Definition75IntegrationPhaseConfiguration d input.deletionTarget.incidence)
        ℝ (Definition73RealAtomTimes input.deletionTarget.incidence))

/-- The head time is the literal removed original atom's time. -/
@[simp]
theorem phaseTimesHeadTailMeasurableEquiv_headTime (d : ℕ)
    (state : Definition75IntegrationPhaseTimeConfiguration d source.incidence) :
    (input.phaseTimesHeadTailMeasurableEquiv d state).1.1 =
      state.2 input.currentAtom := by
  exact input.realAtomTimesHeadTailMeasurableEquiv_fst state.2

/-- Every head phase is read from its exact original upper edge. -/
@[simp]
theorem phaseTimesHeadTailMeasurableEquiv_upperPhase (d : ℕ)
    (state : Definition75IntegrationPhaseTimeConfiguration d source.incidence)
    (slot : Fin 2) :
    (input.phaseTimesHeadTailMeasurableEquiv d state).1.2 slot =
      state.1 (input.upperIntegrationEdgeAtSlot slot) := by
  exact input.nonBottomPhaseMeasurableEquiv_fst d state.1 slot

/-- Each target integration phase reads the exact retained original edge. -/
@[simp]
theorem phaseTimesHeadTailMeasurableEquiv_targetPhase (d : ℕ)
    (state : Definition75IntegrationPhaseTimeConfiguration d source.incidence)
    (edge : Definition75IntegrationEdge input.deletionTarget.incidence) :
    (input.phaseTimesHeadTailMeasurableEquiv d state).2.1 edge =
      state.1 (input.integrationEdgeSource edge) := by
  exact input.nonBottomPhaseMeasurableEquiv_snd d state.1 edge

/-- Each target time reads the exact retained original atom. -/
@[simp]
theorem phaseTimesHeadTailMeasurableEquiv_targetTime (d : ℕ)
    (state : Definition75IntegrationPhaseTimeConfiguration d source.incidence)
    (atom : input.deletionTarget.incidence.Atom) :
    (input.phaseTimesHeadTailMeasurableEquiv d state).2.2 atom =
      state.2 (input.retainedAtomEquiv.symm atom).1 := by
  exact input.realAtomTimesHeadTailMeasurableEquiv_snd state.2 atom

/-- The inverse chart reconstructs both original source blocks through the
already proved literal phase and time inverse equivalences. -/
@[simp]
theorem phaseTimesHeadTailMeasurableEquiv_symm_apply (d : ℕ)
    (head : ℝ × (Fin 2 → Boltzmann.PhasePoint d))
    (tail : Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence) :
    (input.phaseTimesHeadTailMeasurableEquiv d).symm (head, tail) =
      ((input.nonBottomPhaseMeasurableEquiv d).symm (head.2, tail.1),
        input.realAtomTimesHeadTailMeasurableEquiv.symm (head.1, tail.2)) := rfl

/-- Exact product-volume preservation for the joint chart. All source and
target measures are ordinary literal Lebesgue products with coefficient one. -/
theorem measurePreserving_phaseTimesHeadTailMeasurableEquiv (d : ℕ) :
    MeasurePreserving (input.phaseTimesHeadTailMeasurableEquiv d)
      ((volume : Measure (Definition75IntegrationPhaseConfiguration d source.incidence)).prod
        (definition73RealAtomTimeLebesgueVolume source.incidence))
      (((volume : Measure ℝ).prod
        (volume : Measure (Fin 2 → Boltzmann.PhasePoint d))).prod
        ((volume : Measure
          (Definition75IntegrationPhaseConfiguration d input.deletionTarget.incidence)).prod
          (definition73RealAtomTimeLebesgueVolume input.deletionTarget.incidence))) := by
  letI := integrationPhaseVolume_sigmaFinite d source.incidence
  letI := integrationPhaseVolume_sigmaFinite d input.deletionTarget.incidence
  letI : SigmaFinite (volume : Measure (Fin 2 → Boltzmann.PhasePoint d)) :=
    Measure.pi.sigmaFinite (fun _ : Fin 2 ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite (volume : Measure (Definition73RealAtomTimes input.deletionTarget.incidence)) :=
    definition73RealAtomTimeLebesgueVolume_sigmaFinite input.deletionTarget.incidence
  have hsplit := (input.measurePreserving_nonBottomPhaseMeasurableEquiv d).prod
    input.measurePreserving_realAtomTimesHeadTailMeasurableEquiv
  have hregroup := measurePreserving_phaseTimeRegroup
    (Fin 2 → Boltzmann.PhasePoint d)
    (Definition75IntegrationPhaseConfiguration d input.deletionTarget.incidence)
    ℝ (Definition73RealAtomTimes input.deletionTarget.incidence)
  refine (hregroup.comp hsplit).congr
    (input.phaseTimesHeadTailMeasurableEquiv d).measurable ?_
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

/-- The original joint integration domain: all phase variables and the
complete closed source schedule-time domain. -/
def phaseTimesClosedScheduleDomain (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    Set (Definition75IntegrationPhaseTimeConfiguration d source.incidence) :=
  {state | state.2 ∈ definition75ClosedScheduleTimeDomain input.schedule
    source.layers tau tMin}

/-- The joint target domain keeps the head's original closed window and
uses that exact head time as the target schedule's lower endpoint. -/
def phaseTimesHeadTailClosedScheduleDomain (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    Set ((ℝ × (Fin 2 → Boltzmann.PhasePoint d)) ×
      Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence) :=
  {pair | pair.1.1 ∈ definition75ClosedInductionTimeWindow source.layers tau
      input.currentAtom tMin ∧
    pair.2.2 ∈ definition75ClosedScheduleTimeDomain input.inheritedTargetSchedule
      input.deletionTarget.layers tau pair.1.1}

theorem measurableSet_phaseTimesClosedScheduleDomain (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurableSet (input.phaseTimesClosedScheduleDomain d tau tMin) :=
  (RawIncidence.measurableSet_definition75ClosedScheduleTimeDomain
    input.schedule source.layers tau tMin).preimage measurable_snd

theorem measurableSet_phaseTimesHeadTailClosedScheduleDomain (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurableSet (input.phaseTimesHeadTailClosedScheduleDomain d tau tMin) := by
  change MeasurableSet
    ((fun pair : (ℝ × (Fin 2 → Boltzmann.PhasePoint d)) ×
        Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence ↦
      (pair.1.1, pair.2.2)) ⁻¹' input.headTailClosedScheduleTimeDomain tau tMin)
  exact (input.measurableSet_headTailClosedScheduleTimeDomain tau tMin).preimage
    (by fun_prop)

/-- Exact closed-domain membership under the combined chart, with all
phase variables unrestricted and no endpoint discarded. -/
theorem mem_phaseTimesClosedScheduleDomain_iff_headTail (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (state : Definition75IntegrationPhaseTimeConfiguration d source.incidence) :
    state ∈ input.phaseTimesClosedScheduleDomain d tau tMin ↔
      input.phaseTimesHeadTailMeasurableEquiv d state ∈
        input.phaseTimesHeadTailClosedScheduleDomain d tau tMin := by
  exact input.mem_definition75ClosedScheduleTimeDomain_iff_headTail tau tMin state.2

theorem phaseTimesHeadTailMeasurableEquiv_preimage_closedDomain (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    input.phaseTimesHeadTailMeasurableEquiv d ⁻¹'
        input.phaseTimesHeadTailClosedScheduleDomain d tau tMin =
      input.phaseTimesClosedScheduleDomain d tau tMin := by
  ext state
  exact (input.mem_phaseTimesClosedScheduleDomain_iff_headTail d tau tMin state).symm

/-- The combined chart preserves volume restricted to the exact joint
closed integration domain. -/
theorem measurePreserving_phaseTimesHeadTailMeasurableEquiv_closedDomain (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurePreserving (input.phaseTimesHeadTailMeasurableEquiv d)
      ((definition75IntegrationPhaseTimeVolume d source.incidence).restrict
        (input.phaseTimesClosedScheduleDomain d tau tMin))
      (((definition75HeadPhaseVolume d).prod
        (definition75IntegrationPhaseTimeVolume d input.deletionTarget.incidence)).restrict
        (input.phaseTimesHeadTailClosedScheduleDomain d tau tMin)) := by
  simpa only [definition75IntegrationPhaseTimeVolume_eq_prod,
    definition75HeadPhaseVolume_eq_prod,
    input.phaseTimesHeadTailMeasurableEquiv_preimage_closedDomain d tau tMin] using
    (input.measurePreserving_phaseTimesHeadTailMeasurableEquiv d).restrict_preimage
      (input.measurableSet_phaseTimesHeadTailClosedScheduleDomain d tau tMin)

/-- Ordinary nonnegative change of variables on the combined closed
domain. The measurable equivalence needs no integrand-measurability premise. -/
theorem lintegral_phaseTimes_closedDomain_eq_headTail (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (F : (ℝ × (Fin 2 → Boltzmann.PhasePoint d)) ×
      Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence → ℝ≥0∞) :
    ∫⁻ state in input.phaseTimesClosedScheduleDomain d tau tMin,
      F (input.phaseTimesHeadTailMeasurableEquiv d state)
        ∂definition75IntegrationPhaseTimeVolume d source.incidence =
      ∫⁻ pair in input.phaseTimesHeadTailClosedScheduleDomain d tau tMin, F pair
        ∂((definition75HeadPhaseVolume d).prod
          (definition75IntegrationPhaseTimeVolume d input.deletionTarget.incidence)) :=
  (input.measurePreserving_phaseTimesHeadTailMeasurableEquiv_closedDomain d tau tMin).lintegral_comp_emb
    (input.phaseTimesHeadTailMeasurableEquiv d).measurableEmbedding F

/-- Joint Tonelli in precisely the blocks fixed before (7.14): the removed
time and two upper phases, followed by the actual target phase-time tuple.
The target's time domain starts at the removed time in the outer block. -/
theorem lintegral_phaseTimes_closedDomain_eq_iterated (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (F : (ℝ × (Fin 2 → Boltzmann.PhasePoint d)) ×
      Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ state in input.phaseTimesClosedScheduleDomain d tau tMin,
      F (input.phaseTimesHeadTailMeasurableEquiv d state)
        ∂definition75IntegrationPhaseTimeVolume d source.incidence =
      ∫⁻ head in (definition75ClosedInductionTimeWindow source.layers tau
          input.currentAtom tMin) ×ˢ (Set.univ : Set (Fin 2 → Boltzmann.PhasePoint d)),
        ∫⁻ tail in {state : Definition75IntegrationPhaseTimeConfiguration d
            input.deletionTarget.incidence |
          state.2 ∈ definition75ClosedScheduleTimeDomain input.inheritedTargetSchedule
            input.deletionTarget.layers tau head.1}, F (head, tail)
          ∂definition75IntegrationPhaseTimeVolume d input.deletionTarget.incidence
            ∂definition75HeadPhaseVolume d := by
  letI := integrationPhaseVolume_sigmaFinite d input.deletionTarget.incidence
  letI : SigmaFinite (definition75IntegrationPhaseTimeVolume d input.deletionTarget.incidence) := by
    unfold definition75IntegrationPhaseTimeVolume
    infer_instance
  have hhead : MeasurableSet
      ((definition75ClosedInductionTimeWindow source.layers tau input.currentAtom tMin) ×ˢ
        (Set.univ : Set (Fin 2 → Boltzmann.PhasePoint d))) :=
    (measurableSet_definition75ClosedInductionTimeWindow
      source.layers tau input.currentAtom tMin).prod MeasurableSet.univ
  rw [input.lintegral_phaseTimes_closedDomain_eq_headTail d tau tMin F]
  rw [← lintegral_indicator
    (input.measurableSet_phaseTimesHeadTailClosedScheduleDomain d tau tMin)]
  rw [lintegral_prod
    (μ := definition75HeadPhaseVolume d)
    (ν := definition75IntegrationPhaseTimeVolume d input.deletionTarget.incidence) _
    (hF.indicator
      (input.measurableSet_phaseTimesHeadTailClosedScheduleDomain d tau tMin)).aemeasurable]
  rw [← lintegral_indicator hhead]
  apply lintegral_congr
  intro head
  by_cases hwindow : head.1 ∈ definition75ClosedInductionTimeWindow source.layers tau
      input.currentAtom tMin
  · rw [Set.indicator_of_mem (show head ∈
        (definition75ClosedInductionTimeWindow source.layers tau input.currentAtom tMin) ×ˢ
          (Set.univ : Set (Fin 2 → Boltzmann.PhasePoint d)) from ⟨hwindow, Set.mem_univ _⟩)]
    have htailSet : MeasurableSet
        {state : Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence |
          state.2 ∈ definition75ClosedScheduleTimeDomain input.inheritedTargetSchedule
            input.deletionTarget.layers tau head.1} :=
      (RawIncidence.measurableSet_definition75ClosedScheduleTimeDomain
        input.inheritedTargetSchedule input.deletionTarget.layers tau head.1).preimage
          measurable_snd
    rw [← lintegral_indicator
      (μ := definition75IntegrationPhaseTimeVolume d input.deletionTarget.incidence)
      htailSet (fun tail ↦ F (head, tail))]
    apply lintegral_congr
    intro tail
    by_cases htail : tail.2 ∈ definition75ClosedScheduleTimeDomain
        input.inheritedTargetSchedule input.deletionTarget.layers tau head.1
    · have htailMem : tail ∈
          {state : Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence |
            state.2 ∈ definition75ClosedScheduleTimeDomain input.inheritedTargetSchedule
              input.deletionTarget.layers tau head.1} := htail
      simp only [Set.indicator_of_mem htailMem,
        Set.indicator_of_mem (show (head, tail) ∈
          input.phaseTimesHeadTailClosedScheduleDomain d tau tMin from ⟨hwindow, htail⟩)]
    · have hpair : (head, tail) ∉
          input.phaseTimesHeadTailClosedScheduleDomain d tau tMin := fun h ↦ htail h.2
      have htailMem : tail ∉
          {state : Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence |
            state.2 ∈ definition75ClosedScheduleTimeDomain input.inheritedTargetSchedule
              input.deletionTarget.layers tau head.1} := htail
      simp only [Set.indicator_of_notMem hpair, Set.indicator_of_notMem htailMem]
  · rw [Set.indicator_of_notMem (show head ∉
        (definition75ClosedInductionTimeWindow source.layers tau input.currentAtom tMin) ×ˢ
          (Set.univ : Set (Fin 2 → Boltzmann.PhasePoint d)) from fun h ↦ hwindow h.1)]
    have hzero : (fun tail : Definition75IntegrationPhaseTimeConfiguration d
        input.deletionTarget.incidence ↦
      (input.phaseTimesHeadTailClosedScheduleDomain d tau tMin).indicator F (head, tail)) = 0 := by
      funext tail
      exact Set.indicator_of_notMem
        (show (head, tail) ∉ input.phaseTimesHeadTailClosedScheduleDomain d tau tMin
          from fun h ↦ hwindow h.1) F
    rw [hzero]
    exact lintegral_zero

/-- Original-integrand form of joint Tonelli: the same source function is
evaluated after reconstructing its literal phase and time coordinates. -/
theorem lintegral_source_phaseTimes_closedDomain_eq_iterated (d : ℕ)
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (G : Definition75IntegrationPhaseTimeConfiguration d source.incidence → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ state in input.phaseTimesClosedScheduleDomain d tau tMin, G state
        ∂definition75IntegrationPhaseTimeVolume d source.incidence =
      ∫⁻ head in (definition75ClosedInductionTimeWindow source.layers tau
          input.currentAtom tMin) ×ˢ (Set.univ : Set (Fin 2 → Boltzmann.PhasePoint d)),
        ∫⁻ tail in {state : Definition75IntegrationPhaseTimeConfiguration d
            input.deletionTarget.incidence |
          state.2 ∈ definition75ClosedScheduleTimeDomain input.inheritedTargetSchedule
            input.deletionTarget.layers tau head.1},
          G ((input.phaseTimesHeadTailMeasurableEquiv d).symm (head, tail))
            ∂definition75IntegrationPhaseTimeVolume d input.deletionTarget.incidence
              ∂definition75HeadPhaseVolume d := by
  have h := input.lintegral_phaseTimes_closedDomain_eq_iterated d tau tMin
    (fun pair ↦ G ((input.phaseTimesHeadTailMeasurableEquiv d).symm pair))
    (hG.comp (input.phaseTimesHeadTailMeasurableEquiv d).symm.measurable)
  simpa only [MeasurableEquiv.symm_apply_apply] using h

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
