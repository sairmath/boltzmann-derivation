module

public import Boltzmann.Molecule.Definition93OriginalCrossTopJointPairSource
public import Boltzmann.Molecule.Definition93TwoContactJointReversal
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume

/-!
# Literal original fixed phases and signed clocks after two-contact reversal


Locked arXiv:2408.07818v3, Proposition9.3(2), printed79--82, the symmetry
preceding Case1 and reflected Case2 (9.35)--(9.40). The original bond11
source is represented using the actual swapped G presentation supplied by
C1402. Its complete decoder receives the two reversed joints from C1397,
with the G branch exchange restored INSIDE that decoder.

Every original incoming/outgoing pair, both original fixed labels and all
original clocks are read pointwise. For new kernel00 clocks (sF,sG), the
old clocks are (-sG,-sF). The original strict domain is evaluated at this
negative-time function; it is not replaced by the positive-time domain.

The swapped-presentation fields are exactly the genuine witnesses returned
by C1402, not contact/support or source-law assumptions. Proposed phase
pairs and signed clocks are arbitrary, including dimension zero. No
radius, collision kind, kernel-AE, physical fiber or gain claim is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CrossTopReflectedReadbacks

open CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open OpposedCCJointPairSource TwoContactJointReversal
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

/-- The SAME original bond11 decoder after joint reversal retains all four
phase pairs and the literal ALL-fixed reader. Its original time domain is
read at F=-newG.time and G=-newF.time, with no clock-window substitution. -/
theorem terminalPairDecoder_reflected_readbacks
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (swapped : data.incidence.Definition73AtomBranchPresentationFamily)
    (sameFirst : swapped F = presentations F)
    (exchanged : SimultaneouslySwapped (presentations G) (swapped G))
    (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
    (c : PhasePoint d) (topF : PhasePoint d × PhasePoint d)
    (f g : ℝ × (PhasePoint d × PhasePoint d)) :
    let jointF := reverseSwapJoint (g.1, (g.2, (f.2.1, c)))
    let jointG := orientJoint 0 (reverseSwapJoint (f.1, (f.2, topF)))
    let state := terminalPairDecoder data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule (jointF, jointG)
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let boundary : PhasePoint d × PhasePoint d :=
      ((g.2.2.1, -g.2.2.2), (topF.1.1, -topF.1.2))
    let reflectedTimes : data.incidence.Atom → ℝ :=
      fun atom => if atom = F then -g.1 else -f.1
    (presentations F).incomingPhasePair state.1 = Prod.swap (reversePair (f.2.1, c)) ∧
      (presentations F).outgoingPhasePair state.1 = Prod.swap (reversePair g.2) ∧
      (presentations G).incomingPhasePair state.1 = Prod.swap (reversePair topF) ∧
      (presentations G).outgoingPhasePair state.1 = Prod.swap (reversePair f.2) ∧
      state.1 ((presentations F).topEdgeAtSlot 0) = boundary.1 ∧
      state.1 ((presentations G).bottomEdgeAtSlot 1) = boundary.2 ∧
      state.2 F = -g.1 ∧ state.2 G = -f.1 ∧
      state.2 = reflectedTimes ∧
      chart (definition73RestrictFixedPhase d data.incidence state.1) = boundary ∧
      definition73RestrictFixedPhase d data.incidence state.1 = chart.symm boundary ∧
      (∀ tau : PositiveLayerWidth,
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ↔
          reflectedTimes ∈ definition73RealAssociatedTimeDomain data.layers tau) := by
  let jointF := reverseSwapJoint (g.1, (g.2, (f.2.1, c)))
  let jointG := orientJoint 0 (reverseSwapJoint (f.1, (f.2, topF)))
  let state := terminalPairDecoder data wellFormed F G different exhaustive swapped
    bond bondForm uniqueBond swappedSecondBond noEmpty schedule (jointF, jointG)
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let boundary : PhasePoint d × PhasePoint d :=
    ((g.2.2.1, -g.2.2.2), (topF.1.1, -topF.1.2))
  let reflectedTimes : data.incidence.Atom → ℝ :=
    fun atom => if atom = F then -g.1 else -f.1
  have swappedFirstBond : (swapped F).bottomEdgeAtSlot 1 = bond := by
    rw [sameFirst]
    exact firstBond
  have sharedTop : (jointF.2.1.2, jointG.2.2.2) = jointG.2.2 := by
    rfl
  have reads := IncomingOMixedRawReadback.terminalRawChart_two_contact_readbacks
    data wellFormed F G different exhaustive swapped 1 bond bondForm uniqueBond
    swappedFirstBond swappedSecondBond noEmpty schedule
    (jointF.2.2.1, (jointF.2.2.2, jointG.2.2.2))
    jointF.2.1 jointG.2.1 jointF.1 jointG.1
  simp only [definition73PhasePairAtSlot_one] at reads
  rw [sharedTop] at reads
  change (swapped F).incomingPhasePair state.1 = jointF.2.1 ∧
    (swapped F).outgoingPhasePair state.1 = jointF.2.2 ∧ state.2 F = jointF.1 ∧
    (swapped G).incomingPhasePair state.1 = jointG.2.1 ∧
    (swapped G).outgoingPhasePair state.1 = jointG.2.2 ∧ state.2 G = jointG.1 at reads
  have firstInput : (presentations F).incomingPhasePair state.1 =
      Prod.swap (reversePair (f.2.1, c)) := by
    simpa only [sameFirst, jointF, reverseSwapJoint] using reads.1
  have firstOutput : (presentations F).outgoingPhasePair state.1 =
      Prod.swap (reversePair g.2) := by
    simpa only [sameFirst, jointF, reverseSwapJoint] using reads.2.1
  have secondInput :=
    (incomingPhasePair_eq_swap_of_simultaneouslySwapped exchanged state.1).trans
      (congrArg Prod.swap reads.2.2.2.1)
  change (presentations G).incomingPhasePair state.1 =
    Prod.swap (reversePair topF) at secondInput
  have secondOutput :=
    (outgoingPhasePair_eq_swap_of_simultaneouslySwapped exchanged state.1).trans
      (congrArg Prod.swap reads.2.2.2.2.1)
  change (presentations G).outgoingPhasePair state.1 =
    Prod.swap (reversePair f.2) at secondOutput
  have firstFixed := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) firstOutput
  change state.1 ((presentations F).topEdgeAtSlot 0) = boundary.1 at firstFixed
  have secondFixed := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2) secondInput
  change state.1 ((presentations G).bottomEdgeAtSlot 1) = boundary.2 at secondFixed
  have firstTime : state.2 F = -g.1 := reads.2.2.1
  have secondTime : state.2 G = -f.1 := reads.2.2.2.2.2
  have timeRead : state.2 = reflectedTimes := by
    funext atom
    rcases exhaustive atom with atF | atG
    · subst atom
      simpa only [reflectedTimes, ite_eq_left rfl] using firstTime
    · subst atom
      simpa only [reflectedTimes, ite_eq_right different.symm] using secondTime
  have chartRead : chart (definition73RestrictFixedPhase d data.incidence state.1) =
      boundary := by
    change (state.1 ((presentations F).topEdgeAtSlot 0),
      state.1 ((presentations G).bottomEdgeAtSlot 1)) = boundary
    exact Prod.ext firstFixed secondFixed
  have inverseRead : definition73RestrictFixedPhase d data.incidence state.1 =
      chart.symm boundary := by
    calc
      _ = chart.symm (chart (definition73RestrictFixedPhase d data.incidence state.1)) :=
        (chart.symm_apply_apply _).symm
      _ = chart.symm boundary := congrArg chart.symm chartRead
  refine ⟨firstInput, firstOutput, secondInput, secondOutput, firstFixed, secondFixed,
    firstTime, secondTime, timeRead, chartRead, inverseRead, ?_⟩
  intro tau
  rw [timeRead]

end

end Boltzmann.Molecule.CrossTopReflectedReadbacks
