module

public import Boltzmann.Molecule.Definition93OrientedActualFixedSourcePair
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# Strict-contact evaluation of the actual anchored G source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the oriented j=2 source step toward (9.26).

The existing actual fixed-output source law is evaluated with the SAME
arbitrary measurable ENNReal test of the complete recovered original raw
state. The supplied free state, original all-fixed tuple, actual G bottom
seed and outgoing-pair/time update are unchanged. No factorization of Q,
source identity, alignment, contact-event measurability or AE premise is
assumed.

For C, strict contact is tested at the velocity-reversed ordered top pair.
The drawn bottom pair reverses BOTH serial-output velocities, and the
actual G clock is the NEGATIVE of the supplied strict-contact time. For O,
the input pair and signed clock are unchanged. The absence of such strict
contact makes this restricted regular source zero. These are NOT formulas
for the paper's weak/grazing collision indicator, unrestricted Delta, or
an every-original-mixed-fixed-fiber identity. No dimension or epsilon
positivity is needed for these conditional local laws. The explicit
no-empty geometry is retained to supply G's existing bottom-pair chart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFixedSourceContactEvaluation

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration CollisionJointReversal ActualFullOneAtomSource
open OrientedActualFixedSourcePair OrientedTwoAtomCutCarriers GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

private theorem lintegral_backward_pair_at_contact {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (pair : PhasePoint d × PhasePoint d)
    (test : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞) {time : ℝ}
    (contact : let input := match kind with | .C => reversePair pair | .O => pair
      time ∈ definition73IncomingTimes (input.1.1 - input.2.1) (input.1.2 - input.2.2) ∧
        ‖input.1.1 - input.2.1 + time • (input.1.2 - input.2.2)‖ = epsilon) :
    (∫⁻ output, test output ∂(match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun z : PhasePoint d × PhasePoint d => (epsilon, z))
          (measurable_const.prodMk measurable_id)) pair) =
      test (match (generalizing := false) kind with
        | .C => (-time, reversePair
            (definition73SerialOutput .C epsilon (time, reversePair pair)))
        | .O => (time, definition73SerialOutput .O epsilon (time, pair))) := by
  cases kind with
  | C =>
    dsimp only at contact ⊢
    rw [reverseContactKernel_apply,
      definition73RegularContactKernel_eq_dirac .C _ contact.1 contact.2,
      Measure.map_dirac' measurable_reverseOutput, lintegral_dirac]
    rfl
  | O =>
    dsimp only at contact ⊢
    rw [Kernel.comap_apply,
      definition73RegularContactKernel_eq_dirac .O _ contact.1 contact.2, lintegral_dirac]

private theorem lintegral_backward_pair_no_contact {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (pair : PhasePoint d × PhasePoint d)
    (test : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞)
    (absent : let input := match kind with | .C => reversePair pair | .O => pair
      ¬ ∃ time ∈ definition73IncomingTimes (input.1.1 - input.2.1) (input.1.2 - input.2.2),
        ‖input.1.1 - input.2.1 + time • (input.1.2 - input.2.2)‖ = epsilon) :
    (∫⁻ output, test output ∂(match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun z : PhasePoint d × PhasePoint d => (epsilon, z))
          (measurable_const.prodMk measurable_id)) pair) = 0 := by
  cases kind with
  | C =>
    dsimp only at absent ⊢
    rw [reverseContactKernel_apply,
      definition73RegularContactKernel_eq_zero .C epsilon _ absent,
      Measure.map_zero, lintegral_zero_measure]
  | O =>
    dsimp only at absent ⊢
    rw [Kernel.comap_apply,
      definition73RegularContactKernel_eq_zero .O epsilon _ absent, lintegral_zero_measure]

variable {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
      edge = (presentations G).topEdgeAtSlot 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
  (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
  (freeState : Definition73AllEdgeRealAssociatedVariables d
    (generalCutOutputData data wellFormed {F} true).incidence)

local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wellFormed (Singleton.singleton F) true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wellFormed (Singleton.singleton F) false)
local notation "RawFixed" => Definition73AllEdgeRealAssociatedVariables d (Fixed)
local notation "Pair" => PhasePoint d × PhasePoint d
local notation "wholePresentations" => generalCutOriginalBranchPresentationFamily
  wellFormed.linePathWellFormed wellFormed.parentAcyclic (Singleton.singleton F) presentations
local notation "freePresentations" => generalCutOutputBranchPresentationFamily
  data wellFormed (Singleton.singleton F) true (wholePresentations)
local notation "fixedPresentations" => generalCutOutputBranchPresentationFamily
  data wellFormed (Singleton.singleton F) false (wholePresentations)
local notation "freeAtom" =>
  Equiv.symm (generalCutOutputAtomEquiv data wellFormed (Singleton.singleton F) true)
    (Subtype.mk F (by simp))
local notation "fixedSchedule" => generalCutOutputSchedule data wellFormed (Singleton.singleton F) false
  (originalRankWholeCutSchedule data wellFormed (Singleton.singleton F) schedule)
local notation "one" => actual_output_atomCount data wellFormed F G different exhaustive false
local notation "fixedAtom" => RawIncidence.Definition73AtomLinearization.atomAt
  (fixedSchedule) (Fin.cast (Eq.symm (one)) (0 : Fin 1))
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed (Singleton.singleton F) false)
local notation "fixedShape" => actual_output_bottom_shape data wellFormed F G exhaustive
  noEmpty false (fixedAtom) ((fixedPresentations) (fixedAtom))
local notation "parameters" => generalCutOutputFixedParameters data wellFormed (Singleton.singleton F) d false
  (generalCutFixedPhaseFromFree data wellFormed (Singleton.singleton F) d originalFixed
    (definition73RestrictStarPhase d (Free) (Prod.fst freeState)))
local notation "fixedTop" =>
  (fun edge : FixedTopEdge (Fixed) =>
    (parameters) (Subtype.mk (Subtype.val (Subtype.val edge)) (Subtype.property edge)))
local notation "originalRetained" =>
  (Subtype.mk (RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot
      (presentations G) 1) (Iff.mpr (fixed_shape _) (Or.inr rfl)) :
    Definition73FixedEdge data.incidence)
local notation "sharedPair" =>
  ((Prod.fst freeState) (RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot
      ((freePresentations) (freeAtom)) 1),
    originalFixed (originalRetained))
local notation "kindG" => data.incidence.atomKind G
local notation "contactPair" =>
  (match kindG with | .C => reversePair (sharedPair) | .O => (sharedPair))
local notation "backward" =>
  (match kindG with
    | .C => reverseContactKernel d epsilon
    | .O => Kernel.comap (definition73RegularContactKernel d AtomKind.O)
        (fun pair : Pair => (epsilon, pair)) (measurable_const.prodMk measurable_id))
local notation "source" => retainedFixedTopKernel (fixedSchedule) (fixedPath)
  (fixedPresentations) epsilon (fixedTop)
local notation "rawReader" =>
  (fun output : ℝ × Pair =>
    RawIncidence.Definition73AtomBranchPresentation.updateAllEdgePhaseTimeState
      ((fixedPresentations) (fixedAtom))
      (definition73BottomSeed
        (MeasurableEquiv.symm (bottomPairChart d (fixedPath) ((fixedPresentations) (fixedAtom))
          (fixedShape)) (Prod.snd output)))
      ((sharedPair), Prod.fst output))

include different exhaustive bondForm uniqueBond firstBond secondBond noEmpty

/-- At an actual strict contact of the kind-dependent ordered input,
evaluate the SAME original test after full raw-state recovery. In the C
branch the displayed actual G output has clock `-time` and both velocities
reversed; the O branch keeps `time` and its unchanged serial pair. -/
theorem lintegral_actual_fixed_output_original_test_of_strictContact
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) {time : ℝ}
    (strict : time ∈ definition73IncomingTimes
      ((contactPair).1.1 - (contactPair).2.1)
      ((contactPair).1.2 - (contactPair).2.2))
    (radius : ‖(contactPair).1.1 - (contactPair).2.1 +
      time • ((contactPair).1.2 - (contactPair).2.2)‖ = epsilon) :
    let output : ℝ × Pair := match kindG with
      | .C => (-time, reversePair
          (definition73SerialOutput .C epsilon (time, reversePair (sharedPair))))
      | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair))
    (∫⁻ state, Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state))
      ∂source) =
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, (rawReader) output)) := by
  have sectionMeasurable : Measurable
      (fun state : RawFixed => (freeState, state)) :=
    measurable_const.prodMk measurable_id
  have testMeasurable : Measurable
      (fun state : RawFixed =>
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state))) :=
    hQ.comp ((measurable_recoverOriginalCutPair data wellFormed {F} d).comp
      sectionMeasurable)
  have sourceEq := lintegral_actual_fixed_output_retainedTop_eq_pair_seed
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState
    testMeasurable
  change (∫⁻ state, Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state))
      ∂source) =
    ∫⁻ output, Q (recoverOriginalCutPair data wellFormed {F} d
      (freeState, (rawReader) output)) ∂(backward) (sharedPair) at sourceEq
  have evaluation := lintegral_backward_pair_at_contact kindG epsilon (sharedPair)
    (fun output => Q (recoverOriginalCutPair data wellFormed {F} d
      (freeState, (rawReader) output))) (time := time) ⟨strict, radius⟩
  have composed := sourceEq.trans evaluation
  exact composed

/-- If the actual kind-dependent input has no strict incoming contact,
the actual anchored G integral of the recovered original test is zero.
This is the zero law of the restricted regular-contact kernel, not an
assertion about weak/grazing physical contact or unrestricted Delta. -/
theorem lintegral_actual_fixed_output_original_test_eq_zero_of_no_contact
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q)
    (absent : ¬ ∃ time ∈ definition73IncomingTimes
      ((contactPair).1.1 - (contactPair).2.1)
      ((contactPair).1.2 - (contactPair).2.2),
      ‖(contactPair).1.1 - (contactPair).2.1 +
        time • ((contactPair).1.2 - (contactPair).2.2)‖ = epsilon) :
    (∫⁻ state, Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state))
      ∂source) = 0 := by
  have sectionMeasurable : Measurable
      (fun state : RawFixed => (freeState, state)) :=
    measurable_const.prodMk measurable_id
  have testMeasurable : Measurable
      (fun state : RawFixed =>
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state))) :=
    hQ.comp ((measurable_recoverOriginalCutPair data wellFormed {F} d).comp
      sectionMeasurable)
  have sourceEq := lintegral_actual_fixed_output_retainedTop_eq_pair_seed
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState
    testMeasurable
  change (∫⁻ state, Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state))
      ∂source) =
    ∫⁻ output, Q (recoverOriginalCutPair data wellFormed {F} d
      (freeState, (rawReader) output)) ∂(backward) (sharedPair) at sourceEq
  exact sourceEq.trans (lintegral_backward_pair_no_contact kindG epsilon (sharedPair)
    (fun output => Q (recoverOriginalCutPair data wellFormed {F} d
      (freeState, (rawReader) output))) absent)

end

end Boltzmann.Molecule.OrientedActualFixedSourceContactEvaluation
