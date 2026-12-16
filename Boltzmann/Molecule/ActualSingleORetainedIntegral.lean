module

public import Boltzmann.Molecule.ActualSingleOInputReadback
public import Boltzmann.Molecule.Section14FirstLayerPhysicalRoot
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The genuine signed single-O retained input integral

The complete original section14InputQ is evaluated under the every-fixed
slot-zero and slot-one retained measures. The local O kernel is the actual
Dirac or zero contact law. Strict incoming time uniqueness preserves the
sole atom's literal open layer window, including its original clock.

Measurable, integrable g supplies genuine joint L1 through the free shear
and the bound by the two absolute input factors. Only then is signed
composition-product integration used. The original O sign belongs to the
physical consumer and is not inserted into this nonnegative kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleORetainedIntegral

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration ActualSingleORetainedMeasure
open ActualSingleOInputReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Strict incoming radius contact in the actual sole scheduled atom's
original open layer window. The original serial pair is retained. -/
def singleOIncomingWindowContact {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (one : data.incidence.atomCount = 1) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (phases : PhasePoint d × PhasePoint d) : Prop :=
  let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
  let atom := schedule.atomAt index
  ∃ time ∈ Set.Ioo
      ((((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)),
    time ∈ definition73IncomingTimes
      (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) ∧
    ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon

private theorem integral_singleOInput_fiber
    {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (one : data.incidence.atomCount = 1)
    (top_shape : ∀ edge : data.incidence.Edge, data.incidence.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 1)
    (fixed : FixedTopPhase d data.incidence)
    (orderedPair : PhasePoint d → PhasePoint d × PhasePoint d)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (other : PhasePoint d) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    (∫ output,
        data.section14InputQ tau g
          (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair (other, output))
        ∂definition73RegularContactKernel d .O (epsilon, orderedPair other)) =
      (if singleOIncomingWindowContact data schedule one epsilon tau (orderedPair other)
        then (1 : ℝ) else 0) *
      g (Kinetic.freeTransport origin (orderedPair other).1) *
      g (Kinetic.freeTransport origin (orderedPair other).2) := by
  classical
  let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
  let atom := schedule.atomAt index
  let window := Set.Ioo
    ((((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ))
    (((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ))
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      ((orderedPair other).1.1 - (orderedPair other).2.1)
      ((orderedPair other).1.2 - (orderedPair other).2.2),
      ‖(orderedPair other).1.1 - (orderedPair other).2.1 +
        time • ((orderedPair other).1.2 - (orderedPair other).2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    have kernel := definition73RegularContactKernel_eq_dirac .O (orderedPair other) incoming radius
    simp only [definition73SerialOutput] at kernel
    rw [kernel, integral_dirac]
    have read := section14InputQ_singleORetainedRawDecode data schedule hpath presentations
      one top_shape fixed orderedPair tau g (other, (time, orderedPair other))
    change data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair
          (other, (time, orderedPair other))) =
      window.indicator (fun _ : ℝ => (1 : ℝ)) time *
        g (Kinetic.freeTransport origin (orderedPair other).1) *
        g (Kinetic.freeTransport origin (orderedPair other).2) at read
    by_cases inside : time ∈ window
    · have event : singleOIncomingWindowContact data schedule one epsilon tau (orderedPair other) :=
        ⟨time, inside, incoming, radius⟩
      simpa only [ite_eq_left event, Set.indicator_of_mem inside] using read
    · have absent : ¬singleOIncomingWindowContact data schedule one epsilon tau (orderedPair other) := by
        rintro ⟨candidate, candidateInside, candidateIncoming, candidateRadius⟩
        have same : candidate = time :=
          (strictAntiOn_definition73SeparationNorm
            ((orderedPair other).1.1 - (orderedPair other).2.1)
            ((orderedPair other).1.2 - (orderedPair other).2.2)).injOn
            candidateIncoming incoming (candidateRadius.trans radius.symm)
        exact inside (same ▸ candidateInside)
      simpa only [ite_eq_right absent, Set.indicator_of_notMem inside, zero_mul] using read
  · have absent : ¬singleOIncomingWindowContact data schedule one epsilon tau (orderedPair other) := by
      rintro ⟨time, _inside, incoming, radius⟩
      exact contact ⟨time, incoming, radius⟩
    rw [definition73RegularContactKernel_eq_zero .O epsilon (orderedPair other) contact]
    simp only [integral_zero_measure, ite_eq_right absent, zero_mul]

private theorem integrable_singleOInput_joint
    {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (one : data.incidence.atomCount = 1)
    (top_shape : ∀ edge : data.incidence.Edge, data.incidence.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 1)
    (fixed : FixedTopPhase d data.incidence)
    (orderedPair : PhasePoint d → PhasePoint d × PhasePoint d)
    (pairMeasurable : Measurable orderedPair)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (fixedPhase : PhasePoint d)
    (pairFactors : ∀ other : PhasePoint d,
      |g (Kinetic.freeTransport (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
        (orderedPair other).1)| *
      |g (Kinetic.freeTransport (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
        (orderedPair other).2)| =
      |g (Kinetic.freeTransport (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) fixedPhase)| *
      |g (Kinetic.freeTransport (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) other)|) :
    let fiber := (definition73RegularContactKernel d .O).comap
      (fun other : PhasePoint d => (epsilon, orderedPair other))
      (measurable_const.prodMk pairMeasurable)
    Integrable
      (fun point => data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point))
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) := by
  classical
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let fiber := (definition73RegularContactKernel d .O).comap
    (fun other : PhasePoint d => (epsilon, orderedPair other))
    (measurable_const.prodMk pairMeasurable)
  let input := fun point => data.section14InputQ tau g
    (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point)
  letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
    isSFiniteKernel_definition73RegularContactKernel d .O
  have inputMeasurable : Measurable input :=
    (data.section14InputQ_measurable tau g gMeasurable).comp
      (measurable_singleORetainedRawDecode schedule hpath presentations one fixed orderedPair pairMeasurable)
  change Integrable input ((volume : Measure (PhasePoint d)) ⊗ₘ fiber)
  apply (Measure.integrable_compProd_iff inputMeasurable.stronglyMeasurable.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro other
    change Integrable (fun output => input (other, output))
      (definition73RegularContactKernel d .O (epsilon, orderedPair other))
    by_cases contact : ∃ time ∈ definition73IncomingTimes
        ((orderedPair other).1.1 - (orderedPair other).2.1)
        ((orderedPair other).1.2 - (orderedPair other).2.2),
        ‖(orderedPair other).1.1 - (orderedPair other).2.1 +
          time • ((orderedPair other).1.2 - (orderedPair other).2.2)‖ = epsilon
    · obtain ⟨time, incoming, radius⟩ := contact
      rw [definition73RegularContactKernel_eq_dirac .O (orderedPair other) incoming radius]
      exact integrable_dirac (by simp)
    · rw [definition73RegularContactKernel_eq_zero .O epsilon (orderedPair other) contact]
      exact integrable_zero_measure
  · have shiftedIntegrable : Integrable (fun phase => g (Kinetic.freeTransport origin phase)) volume :=
      (Kinetic.measurePreserving_freeTransport origin).integrable_comp_of_integrable gIntegrable
    have boundIntegrable : Integrable
        (fun other : PhasePoint d =>
          |g (Kinetic.freeTransport origin fixedPhase)| * |g (Kinetic.freeTransport origin other)|) volume := by
      simpa only [Real.norm_eq_abs] using
        shiftedIntegrable.norm.const_mul |g (Kinetic.freeTransport origin fixedPhase)|
    have outerMeasurable : StronglyMeasurable
        (fun other : PhasePoint d => ∫ output, ‖input (other, output)‖ ∂fiber other) :=
      inputMeasurable.stronglyMeasurable.norm.integral_kernel_prod_right'
    apply boundIntegrable.mono' outerMeasurable.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro other
    have nonnegative : 0 ≤ ∫ output, ‖input (other, output)‖ ∂fiber other :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg nonnegative]
    have value : (∫ output, ‖input (other, output)‖ ∂fiber other) =
        (if singleOIncomingWindowContact data schedule one epsilon tau (orderedPair other)
          then (1 : ℝ) else 0) *
        |g (Kinetic.freeTransport origin (orderedPair other).1)| *
        |g (Kinetic.freeTransport origin (orderedPair other).2)| := by
      change (∫ output,
        |data.section14InputQ tau g
          (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair (other, output))|
        ∂definition73RegularContactKernel d .O (epsilon, orderedPair other)) = _
      simp_rw [MoleculeData.section14InputQ_abs]
      exact integral_singleOInput_fiber data schedule hpath presentations one top_shape fixed orderedPair
        epsilon tau (fun phase => |g phase|) other
    rw [value]
    by_cases event : singleOIncomingWindowContact data schedule one epsilon tau (orderedPair other)
    · simp only [ite_eq_left event, one_mul]
      exact le_of_eq (pairFactors other)
    · simp only [ite_eq_right event, zero_mul]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

section SlotZero

variable {d : ℕ} (data : MoleculeData)
  (schedule : data.incidence.Definition73AtomLinearization)
  (hpath : data.incidence.LinePathWellFormed)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (one : data.incidence.atomCount = 1)
  (kindEq : data.incidence.atomKind
    (schedule.atomAt (⟨0, by omega⟩ : Fin data.incidence.atomCount)) = .O)
  (top_shape : ∀ edge : data.incidence.Edge, data.incidence.IsTopEnd edge ↔
    edge = (presentations (schedule.atomAt
      (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 1)
  (fixed_shape : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges ↔
    edge = (presentations (schedule.atomAt
      (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 0)
  (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
  (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
  (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)

include one kindEq top_shape fixed_shape gMeasurable gIntegrable

/-- The actual complete signed input is integrable under every original
slot-0 retained fixed-top measure. Joint L1 is produced from g L1. -/
theorem integrable_retainedInput_slotZero :
    Integrable (data.section14InputQ tau g)
      (retainedFixedTopKernel schedule hpath presentations epsilon fixed) := by
  classical
  let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  let first : FixedTopEdge data.incidence :=
    ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let orderedPair := fun other : PhasePoint d => (fixed first, other)
  let fiber := (definition73RegularContactKernel d .O).comap
    (fun other : PhasePoint d => (epsilon, orderedPair other))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have joint : Integrable
      (fun point => data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point))
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) :=
    integrable_singleOInput_joint data schedule hpath presentations one top_shape fixed orderedPair
      (measurable_const.prodMk measurable_id) epsilon tau g gMeasurable gIntegrable
      (fixed first) (fun _ => rfl)
  have measureLaw := retainedFixedTopKernel_eq_map_compProd_O_slotZero schedule hpath presentations
    one kindEq top_shape fixed_shape epsilon fixed
  change retainedFixedTopKernel schedule hpath presentations epsilon fixed =
    Measure.map (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair)
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) at measureLaw
  rw [measureLaw]
  exact (integrable_map_measure
    (data.section14InputQ_measurable tau g gMeasurable).stronglyMeasurable.aestronglyMeasurable
    (measurable_singleORetainedRawDecode schedule hpath presentations one fixed orderedPair
      (measurable_const.prodMk measurable_id)).aemeasurable).mpr joint

/-- The genuine complete section14InputQ integral at every fixed top in
original slot 0 is the sole actual layer's strict incoming contact
indicator times the two signed, original ellLo-shifted input factors. -/
theorem integral_retainedInput_slotZero :
    let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let first : FixedTopEdge data.incidence :=
      ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    (∫ state, data.section14InputQ tau g state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫ other : PhasePoint d,
        (if singleOIncomingWindowContact data schedule one epsilon tau (fixed first, other)
          then (1 : ℝ) else 0) *
        g (Kinetic.freeTransport origin (fixed first)) *
        g (Kinetic.freeTransport origin other) ∂volume := by
  classical
  let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  let first : FixedTopEdge data.incidence :=
    ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let orderedPair := fun other : PhasePoint d => (fixed first, other)
  let fiber := (definition73RegularContactKernel d .O).comap
    (fun other : PhasePoint d => (epsilon, orderedPair other))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
    isSFiniteKernel_definition73RegularContactKernel d .O
  have joint : Integrable
      (fun point => data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point))
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) :=
    integrable_singleOInput_joint data schedule hpath presentations one top_shape fixed orderedPair
      (measurable_const.prodMk measurable_id) epsilon tau g gMeasurable gIntegrable
      (fixed first) (fun _ => rfl)
  calc
    _ = ∫ point, data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point)
        ∂((volume : Measure (PhasePoint d)) ⊗ₘ fiber) :=
      integral_retainedFixedTopKernel_eq_joint_O_slotZero schedule hpath presentations
        one kindEq top_shape fixed_shape epsilon fixed
        (data.section14InputQ_measurable tau g gMeasurable)
    _ = ∫ other : PhasePoint d, ∫ output,
        data.section14InputQ tau g
          (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair (other, output))
        ∂fiber other ∂volume :=
      Measure.integral_compProd (f := fun point => data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point)) joint
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro other
      exact integral_singleOInput_fiber data schedule hpath presentations one top_shape fixed orderedPair
        epsilon tau g other

end SlotZero

section SlotOne

variable {d : ℕ} (data : MoleculeData)
  (schedule : data.incidence.Definition73AtomLinearization)
  (hpath : data.incidence.LinePathWellFormed)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (one : data.incidence.atomCount = 1)
  (kindEq : data.incidence.atomKind
    (schedule.atomAt (⟨0, by omega⟩ : Fin data.incidence.atomCount)) = .O)
  (top_shape : ∀ edge : data.incidence.Edge, data.incidence.IsTopEnd edge ↔
    edge = (presentations (schedule.atomAt
      (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 1)
  (fixed_shape : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges ↔
    edge = (presentations (schedule.atomAt
      (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 1)
  (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
  (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
  (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)

include one kindEq top_shape fixed_shape gMeasurable gIntegrable

/-- The actual complete signed input is integrable under every original
slot-1 retained fixed-top measure. Joint L1 is produced from g L1. -/
theorem integrable_retainedInput_slotOne :
    Integrable (data.section14InputQ tau g)
      (retainedFixedTopKernel schedule hpath presentations epsilon fixed) := by
  classical
  let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  let second : FixedTopEdge data.incidence :=
    ⟨⟨presentation.topEdgeAtSlot 1, (top_shape _).mpr (Or.inr rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let orderedPair := fun other : PhasePoint d => (other, fixed second)
  let fiber := (definition73RegularContactKernel d .O).comap
    (fun other : PhasePoint d => (epsilon, orderedPair other))
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have joint : Integrable
      (fun point => data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point))
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) :=
    integrable_singleOInput_joint data schedule hpath presentations one top_shape fixed orderedPair
      (measurable_id.prodMk measurable_const) epsilon tau g gMeasurable gIntegrable
      (fixed second) (fun _ => mul_comm _ _)
  have measureLaw := retainedFixedTopKernel_eq_map_compProd_O_slotOne schedule hpath presentations
    one kindEq top_shape fixed_shape epsilon fixed
  change retainedFixedTopKernel schedule hpath presentations epsilon fixed =
    Measure.map (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair)
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) at measureLaw
  rw [measureLaw]
  exact (integrable_map_measure
    (data.section14InputQ_measurable tau g gMeasurable).stronglyMeasurable.aestronglyMeasurable
    (measurable_singleORetainedRawDecode schedule hpath presentations one fixed orderedPair
      (measurable_id.prodMk measurable_const)).aemeasurable).mpr joint

/-- The genuine complete section14InputQ integral at every fixed top in
original slot 1 is the sole actual layer's strict incoming contact
indicator times the two signed, original ellLo-shifted input factors. -/
theorem integral_retainedInput_slotOne :
    let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let second : FixedTopEdge data.incidence :=
      ⟨⟨presentation.topEdgeAtSlot 1, (top_shape _).mpr (Or.inr rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    (∫ state, data.section14InputQ tau g state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫ other : PhasePoint d,
        (if singleOIncomingWindowContact data schedule one epsilon tau (other, fixed second)
          then (1 : ℝ) else 0) *
        g (Kinetic.freeTransport origin (fixed second)) *
        g (Kinetic.freeTransport origin other) ∂volume := by
  classical
  let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  let second : FixedTopEdge data.incidence :=
    ⟨⟨presentation.topEdgeAtSlot 1, (top_shape _).mpr (Or.inr rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let orderedPair := fun other : PhasePoint d => (other, fixed second)
  let fiber := (definition73RegularContactKernel d .O).comap
    (fun other : PhasePoint d => (epsilon, orderedPair other))
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
    isSFiniteKernel_definition73RegularContactKernel d .O
  have joint : Integrable
      (fun point => data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point))
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) :=
    integrable_singleOInput_joint data schedule hpath presentations one top_shape fixed orderedPair
      (measurable_id.prodMk measurable_const) epsilon tau g gMeasurable gIntegrable
      (fixed second) (fun _ => mul_comm _ _)
  calc
    _ = ∫ point, data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point)
        ∂((volume : Measure (PhasePoint d)) ⊗ₘ fiber) :=
      integral_retainedFixedTopKernel_eq_joint_O_slotOne schedule hpath presentations
        one kindEq top_shape fixed_shape epsilon fixed
        (data.section14InputQ_measurable tau g gMeasurable)
    _ = ∫ other : PhasePoint d, ∫ output,
        data.section14InputQ tau g
          (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair (other, output))
        ∂fiber other ∂volume :=
      Measure.integral_compProd (f := fun point => data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point)) joint
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro other
      calc
        _ = (if singleOIncomingWindowContact data schedule one epsilon tau (orderedPair other)
            then (1 : ℝ) else 0) *
          g (Kinetic.freeTransport origin other) *
          g (Kinetic.freeTransport origin (fixed second)) :=
          integral_singleOInput_fiber data schedule hpath presentations one top_shape fixed orderedPair
            epsilon tau g other
        _ = _ := by ring

end SlotOne

end
end Boltzmann.Molecule.ActualSingleORetainedIntegral
