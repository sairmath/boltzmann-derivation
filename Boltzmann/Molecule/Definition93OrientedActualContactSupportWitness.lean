module

public import Boltzmann.Molecule.Definition93OrientedActualFixedSourceContactEvaluation
public import Boltzmann.Molecule.Definition814GeneralCutRecoveredOutputCoordinates

/-!
# Actual strict-contact witnesses carrying the original test and clocks

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the original-support step following (9.26).

A nonzero anchored G integral forces a strict incoming contact of its
actual kind-dependent ordered input. Its existing zero/Dirac laws then
give an explicitly recovered original raw state on which the SAME Q is
nonzero. The original F clock is the actual free clock; the original G
clock is minus the contact time for C and the unchanged contact time for O.
The C drawn pair reverses both velocities exactly as in the source law.

No alignment, prescribed contact, support, AE, source identity or contact
choice measurability is assumed. The no-empty oriented two-atom geometry
is retained from the existing actual bottom-pair source chart. This is
only a strict regular-contact witness, not the paper's weak/grazing
indicator, unrestricted Delta or an original mixed-fixed-fiber identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualContactSupportWitness

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration CollisionJointReversal ActualFullOneAtomSource
open OrientedActualFixedSourceContactEvaluation OrientedTwoAtomCutCarriers
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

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
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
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
      ((freePresentations) (freeAtom)) 1), originalFixed (originalRetained))
local notation "kindG" => data.incidence.atomKind G
local notation "contactPair" =>
  (match kindG with | .C => reversePair (sharedPair) | .O => (sharedPair))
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

/-- A nonzero actual anchored G integral supplies its strict contact and
the explicit original Q-support witness, with both original signed clocks
read back from the same actual cut pair. -/
theorem exists_original_contact_witness_of_actual_fixed_integral_ne_zero
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q)
    (nonzero : (∫⁻ state,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state)) ∂source) ≠ 0) :
    ∃ time : ℝ,
      time ∈ definition73IncomingTimes
        ((contactPair).1.1 - (contactPair).2.1)
        ((contactPair).1.2 - (contactPair).2.2) ∧
      ‖(contactPair).1.1 - (contactPair).2.1 +
        time • ((contactPair).1.2 - (contactPair).2.2)‖ = epsilon ∧
      let output : ℝ × Pair := match kindG with
        | .C => (-time, reversePair
            (definition73SerialOutput .C epsilon (time, reversePair (sharedPair))))
        | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair))
      let recovered := recoverOriginalCutPair data wellFormed {F} d
        (freeState, (rawReader) output)
      Q recovered ≠ 0 ∧
        recovered.2 F = freeState.2 (freeAtom) ∧
        recovered.2 G = (match kindG with | .C => -time | .O => time) := by
  have contact : ∃ time ∈ definition73IncomingTimes
      ((contactPair).1.1 - (contactPair).2.1)
      ((contactPair).1.2 - (contactPair).2.2),
      ‖(contactPair).1.1 - (contactPair).2.1 +
        time • ((contactPair).1.2 - (contactPair).2.2)‖ = epsilon := by
    by_contra absent
    exact nonzero (lintegral_actual_fixed_output_original_test_eq_zero_of_no_contact
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState hQ absent)
  obtain ⟨time, strict, radius⟩ := contact
  refine ⟨time, strict, radius, ?_⟩
  let output : ℝ × Pair := match (generalizing := false) kindG with
    | .C => (-time, reversePair
        (definition73SerialOutput .C epsilon (time, reversePair (sharedPair))))
    | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair))
  let fixedState : RawFixed := (rawReader) output
  let recovered := recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState)
  change Q recovered ≠ 0 ∧ recovered.2 F = freeState.2 (freeAtom) ∧
    recovered.2 G = (match kindG with | .C => -time | .O => time)
  have evaluation := lintegral_actual_fixed_output_original_test_of_strictContact
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState hQ
    (time := time) strict radius
  change (∫⁻ state,
    Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state)) ∂source) =
    Q recovered at evaluation
  have originalFree :
      (generalCutOutputAtomEquiv data wellFormed {F} true (freeAtom)).val = F :=
    Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wellFormed {F} true (freeAtom)).property)
  have originalFixedAtom :
      (generalCutOutputAtomEquiv data wellFormed {F} false (fixedAtom)).val = G := by
    have absent := of_decide_eq_false
      (generalCutOutputAtomEquiv data wellFormed {F} false (fixedAtom)).property
    rcases exhaustive
        (generalCutOutputAtomEquiv data wellFormed {F} false (fixedAtom)).val with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  have freeClock := recoverOriginalCutPair_free_time data wellFormed {F}
    (freeState, fixedState) (freeAtom)
  rw [originalFree] at freeClock
  have fixedClock := recoverOriginalCutPair_fixed_time data wellFormed {F}
    (freeState, fixedState) (fixedAtom)
  rw [originalFixedAtom] at fixedClock
  have updatedClock : fixedState.2 (fixedAtom) = output.1 :=
    ((fixedPresentations) (fixedAtom)).updateAllEdgePhaseTimeState_time_self _ _
  have signedTime : output.1 = (match kindG with | .C => -time | .O => time) := by
    cases kind_eq : data.incidence.atomKind G <;> simp only [output, kind_eq]
  exact ⟨fun zero => nonzero (evaluation.trans zero), freeClock,
    fixedClock.trans (updatedClock.trans signedTime)⟩

end

end Boltzmann.Molecule.OrientedActualContactSupportWitness
