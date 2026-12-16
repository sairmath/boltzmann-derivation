module

public import Boltzmann.Molecule.Definition93OutgoingTwoAtomForwardSource
public import Boltzmann.Molecule.Definition93OutgoingUnfixedDoubleUpdateReadback
public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface

/-!
# Unwindowed time-diagonal nullity for the original two-atom source



Locked arXiv:2408.07818v3, Definition 7.3, printed 64--67, and
Proposition 9.3(1), printed 78--79. For two exhaustive original atoms joined
by their unique bond, the actual scheduled joint source gives zero mass to
equality of their original signed clocks, WITHOUT restriction to D.

The native three-bottom chart leaves the second atom's independent incoming
partner phase free. Its actual first-fixed position/sphere formula makes a
prescribed output time null after integrating that partner position. Tonelli
then applies to the actual dependent two-contact expansion: the second
atom's other incoming phase is still the selected first output.

No fixed-end shape, C/O restriction, source identity, time-nullity premise,
contact support, probability normalization, ambient AE pullback or product
independence of the two kernels is assumed. This is the explicit-geometry
core only; actual whole-{33A} geometry and sharp-D profile convergence are
separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoAtomUnwindowedTimeDiagonal

open Classical MeasureTheory ProbabilityTheory Set
open OutgoingOMixedBottomChart OutgoingTwoAtomForwardSource
open OutgoingUnfixedDoubleUpdateReadback
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem lintegral_fixedFirst_time_singleton_eq_zero
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (first : PhasePoint d) (time : ℝ) :
    (∫⁻ second : PhasePoint d,
      definition73PhaseTimeRegularContactKernel d kind (epsilon, (first, second))
        {output | output.2 = time}) = 0 := by
  let event : Set (Definition73LocalPhaseTimeOutput d) := {output | output.2 = time}
  have hEvent : MeasurableSet event :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hMass : Measurable (fun second : PhasePoint d =>
      definition73PhaseTimeRegularContactKernel d kind (epsilon, (first, second)) event) :=
    ((definition73PhaseTimeRegularContactKernel d kind).measurable_coe hEvent).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have position_zero (velocity : Velocity d) :
      (∫⁻ position : Position d,
        definition73PhaseTimeRegularContactKernel d kind
          (epsilon, (first, (position, velocity))) event) = 0 := by
    let test : Velocity d × Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
      fun input => event.indicator 1 input.2
    have hTest : Measurable test :=
      (measurable_const.indicator hEvent).comp measurable_snd
    have avoid : ∀ᵐ value : ℝ ∂volume, value ≠ time := by
      simpa only [mem_singleton_iff] using
        (measure_eq_zero_iff_ae_notMem.mp
          (measure_singleton time : (volume : Measure ℝ) {time} = 0))
    calc
      _ = ∫⁻ position : Position d, ∫⁻ output, test (position, output)
          ∂definition73PhaseTimeRegularContactKernel d kind
            (epsilon, (first, (position, velocity))) := by
        apply lintegral_congr
        intro position
        exact (lintegral_indicator_one hEvent).symm
      _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ value : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            ENNReal.ofReal (-min (⟪first.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
              test (first.1 + value • (first.2 - velocity) -
                  epsilon • (omega : Velocity d),
                (definition73SerialOutput kind epsilon
                  (value, (first, (first.1 + value • (first.2 - velocity) -
                    epsilon • (omega : Velocity d), velocity))), value))
            ∂HardSphere.collisionSphereMeasure d :=
        FixedFirstPositionSurface.lintegral_phaseTimeRegularContact_fixedFirst_position_sphere
          hd he kind first.1 first.2 velocity hTest
      _ = 0 := by
        apply mul_eq_zero_of_right
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [avoid] with value different
        simp [test, event, different]
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ position : Position d,
        definition73PhaseTimeRegularContactKernel d kind
          (epsilon, (first, (position, velocity))) event :=
      lintegral_prod_symm _ hMass.aemeasurable
    _ = 0 := by simp_rw [position_zero, lintegral_zero]

/-- The actual unwindowed joint source has no equal-time mass for its two
original atoms. All original fixed flags and both C/O kinds are unchanged. -/
theorem scheduledRegularJointMeasure_time_diagonal_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      {state | state.2 F = state.2 G} = 0 := by
  let hp := wellFormed.linePathWellFormed
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  have native := measurePreserving_originalBottomTripleChart data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d
  let seed := fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
    definition73BottomSeed (chart.symm phases)
  let event : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {state | state.2 F = state.2 G}
  let test : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    event.indicator 1
  have hEvent : MeasurableSet event :=
    measurableSet_eq_fun ((measurable_pi_apply F).comp measurable_snd)
      ((measurable_pi_apply G).comp measurable_snd)
  have hTest : Measurable test := measurable_const.indicator hEvent
  letI : IsSFiniteKernel
      (definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
  letI : IsSFiniteKernel
      (definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
  have selectedMeasurable : Measurable
      (fun output : Definition73LocalPhaseTimeOutput d =>
        definition73PhasePairAtSlot output.1 slot) := by
    fin_cases slot
    · change Measurable (fun output : Definition73LocalPhaseTimeOutput d => output.1.1)
      exact measurable_fst.comp measurable_fst
    · change Measurable (fun output : Definition73LocalPhaseTimeOutput d => output.1.2)
      exact measurable_snd.comp measurable_fst
  let nextKernel : Kernel (PhasePoint d × Definition73LocalPhaseTimeOutput d)
      (Definition73LocalPhaseTimeOutput d) :=
    (definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)).comap
      (fun input => (epsilon, (definition73PhasePairAtSlot input.2.1 slot, input.1)))
      (measurable_const.prodMk
        ((selectedMeasurable.comp measurable_snd).prodMk measurable_fst))
  letI : IsSFiniteKernel nextKernel := by
    dsimp only [nextKernel]
    infer_instance
  let nextTest : (PhasePoint d × Definition73LocalPhaseTimeOutput d) ×
      Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
    {input | input.2.2 = input.1.2.2}.indicator 1
  have hNextTest : Measurable nextTest := by
    apply measurable_const.indicator
    exact measurableSet_eq_fun (measurable_snd.comp measurable_snd)
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  let nextMass : PhasePoint d × Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
    fun input => ∫⁻ output, nextTest (input, output) ∂nextKernel input
  have hNextMass : Measurable nextMass :=
    hNextTest.lintegral_kernel_prod_right' (κ := nextKernel)
  have nextMass_eq (last : PhasePoint d) (firstOutput : Definition73LocalPhaseTimeOutput d) :
      nextMass (last, firstOutput) =
        definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (definition73PhasePairAtSlot firstOutput.1 slot, last))
          {output | output.2 = firstOutput.2} := by
    change (∫⁻ output, ({output | output.2 = firstOutput.2} :
      Set (Definition73LocalPhaseTimeOutput d)).indicator 1 output
      ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
        (epsilon, (definition73PhasePairAtSlot firstOutput.1 slot, last))) = _
    exact lintegral_indicator_one (measurableSet_eq_fun measurable_snd measurable_const)
  have nextZero (firstOutput : Definition73LocalPhaseTimeOutput d) :
      (∫⁻ last : PhasePoint d, nextMass (last, firstOutput)) = 0 := by
    simp_rw [nextMass_eq]
    exact lintegral_fixedFirst_time_singleton_eq_zero hd he
      (data.incidence.atomKind G) (definition73PhasePairAtSlot firstOutput.1 slot)
      firstOutput.2
  have lastFirstZero (first second : PhasePoint d) :
      (∫⁻ last : PhasePoint d, ∫⁻ firstOutput, nextMass (last, firstOutput)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
          (epsilon, (first, second))) = 0 := by
    rw [lintegral_lintegral_swap hNextMass.aemeasurable]
    simp_rw [nextZero, lintegral_zero]
  let firstEdge : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 0,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩
  let secondEdge : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩
  let lastEdge : data.incidence.BottomEnd :=
    ⟨(presentations G).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩
  have seedReads (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
      ((seed phases).1 firstEdge.1,
        ((seed phases).1 secondEdge.1, (seed phases).1 lastEdge.1)) = phases := by
    have reads := originalBottomTripleChart_symm_apply data wellFormed F G different
      exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d phases
    change ((chart.symm phases) firstEdge,
      ((chart.symm phases) secondEdge, (chart.symm phases) lastEdge)) = phases at reads
    simpa only [seed, definition73BottomSeed_bottom] using reads
  have expanded (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
      (∫⁻ state, test state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          (chart.symm phases)) =
        ∫⁻ firstOutput, nextMass (phases.2.2, firstOutput)
          ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
            (epsilon, (phases.1, phases.2.1)) := by
    have incomingF : (presentations F).incomingPhasePair (seed phases).1 =
        (phases.1, phases.2.1) := by
      change ((seed phases).1 firstEdge.1, (seed phases).1 secondEdge.1) = _
      exact congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) =>
        (triple.1, triple.2.1)) (seedReads phases)
    have lastRead : (seed phases).1 ((presentations G).bottomEdgeAtSlot 1) = phases.2.2 :=
      congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) =>
        triple.2.2) (seedReads phases)
    have expansion := lintegral_rawBottomBoundaryKernel_two_forward hp schedule F G
      different exhaustive presentations slot (firstBond.trans secondBond.symm)
      epsilon (chart.symm phases) hTest
    change (∫⁻ state, test state
      ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
        (chart.symm phases)) =
      ∫⁻ firstOutput, ∫⁻ secondOutput,
        test ((presentations G).updateAllEdgePhaseTimeState
          ((presentations F).updateAllEdgePhaseTimeState (seed phases) firstOutput) secondOutput)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (presentations G).incomingPhasePair
            ((presentations F).updateAllEdgePhaseTimeState (seed phases) firstOutput).1)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
          (epsilon, (presentations F).incomingPhasePair (seed phases).1) at expansion
    rw [incomingF] at expansion
    refine expansion.trans (lintegral_congr fun firstOutput => ?_)
    have middleRead := (double_update_readbacks_without_fixed_shape data wellFormed F G
      different exhaustive presentations slot bond bondForm uniqueBond firstBond secondBond
      noEmpty (chart.symm phases) firstOutput firstOutput).2.2.1
    change (presentations G).incomingPhasePair
      ((presentations F).updateAllEdgePhaseTimeState (seed phases) firstOutput).1 =
      (definition73PhasePairAtSlot firstOutput.1 slot,
        (seed phases).1 ((presentations G).bottomEdgeAtSlot 1)) at middleRead
    rw [lastRead] at middleRead
    rw [middleRead]
    change (∫⁻ secondOutput, test ((presentations G).updateAllEdgePhaseTimeState
      ((presentations F).updateAllEdgePhaseTimeState (seed phases) firstOutput) secondOutput)
      ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
        (epsilon, (definition73PhasePairAtSlot firstOutput.1 slot, phases.2.2))) =
      ∫⁻ secondOutput, nextTest ((phases.2.2, firstOutput), secondOutput)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (definition73PhasePairAtSlot firstOutput.1 slot, phases.2.2))
    apply lintegral_congr
    intro secondOutput
    have readers := double_update_readbacks_without_fixed_shape data wellFormed F G
      different exhaustive presentations slot bond bondForm uniqueBond firstBond secondBond
      noEmpty (chart.symm phases) firstOutput secondOutput
    have firstTime := congrArg Prod.snd readers.2.1
    have secondTime := congrArg Prod.snd readers.2.2.2.2.1
    change (((presentations G).updateAllEdgePhaseTimeState
      ((presentations F).updateAllEdgePhaseTimeState (seed phases) firstOutput) secondOutput).2 F)
      = firstOutput.2 at firstTime
    change (((presentations G).updateAllEdgePhaseTimeState
      ((presentations F).updateAllEdgePhaseTimeState (seed phases) firstOutput) secondOutput).2 G)
      = secondOutput.2 at secondTime
    simp only [test, event, nextTest, Set.indicator, Set.mem_ofPred_eq, firstTime, secondTime]
    exact if_congr eq_comm rfl rfl
  have hRaw : Measurable (fun bottom : Definition73BottomEndPhaseConfiguration d data.incidence =>
      ∫⁻ state, test state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom) :=
    hTest.lintegral_kernel
  have hTriple : Measurable (fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
      ∫⁻ state, test state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon (chart.symm phases)) :=
    hRaw.comp chart.symm.measurable
  have bottomVolume :
      (letI : Fintype data.incidence.BottomEnd := Fintype.ofFinite data.incidence.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
    have same : Fintype.ofFinite data.incidence.BottomEnd =
        Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype data.incidence.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d data.incidence) from
      @volume (Definition73BottomEndPhaseConfiguration d data.incidence)
        (@MeasureSpace.pi data.incidence.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  calc
    _ = ∫⁻ state, test state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
      (lintegral_indicator_one hEvent).symm
    _ = ∫⁻ bottom, ∫⁻ state, test state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom := by
      have expansion := schedule.lintegral_definition73ScheduledRegularJointMeasure
        presentations epsilon hTest
      rw [bottomVolume] at expansion
      exact expansion
    _ = ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
        ∫⁻ state, test state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon (chart.symm phases)
        ∂((volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) :=
      MeasurePreserving.lintegral_map_equiv
        (fun bottom : Definition73BottomEndPhaseConfiguration d data.incidence =>
          ∫⁻ state, test state
            ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom)
        chart.symm (native.symm chart)
    _ = 0 := by
      rw [lintegral_prod _ hTriple.aemeasurable]
      apply lintegral_eq_zero_of_ae_eq_zero
      apply Filter.Eventually.of_forall
      intro first
      dsimp only
      have sectionMeasurable : Measurable
          (fun pair : PhasePoint d × PhasePoint d => (first, pair)) :=
        measurable_const.prodMk measurable_id
      have hSection : Measurable (fun pair : PhasePoint d × PhasePoint d =>
          ∫⁻ state, test state
            ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
              (chart.symm (first, pair))) := hTriple.comp sectionMeasurable
      rw [lintegral_prod _ hSection.aemeasurable]
      apply lintegral_eq_zero_of_ae_eq_zero
      apply Filter.Eventually.of_forall
      intro second
      dsimp only
      simp_rw [expanded]
      exact lastFirstZero first second

end

end Boltzmann.Molecule.TwoAtomUnwindowedTimeDiagonal
