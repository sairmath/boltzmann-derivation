module

public import Boltzmann.Molecule.Definition814OriginalChainBranchResidual
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.Definition812GeneralCutAnchoredIntegral

/-!
# Original O-copy equations through one actual anchored cut

The source is Definition 8.12 and the proof of Proposition 9.9 in the
locked paper, printed pages 71--72 and 94--95. Both ordered phase-copy
equations are assumed at every ORIGINAL O-atom. They imply the actual
consumed-bond diagonal, and the existing same-port phase-pair identities
then preserve them on either actual standalone output.

The output presentation, fixed parameters, star inputs and signed clocks
are the existing constructed ones. No contact, radial constraint, C-atom
equation, normal, source measure or child-diagonal premise is used.
The all-O-copy hypothesis is explicit: it is not asserted for arbitrary
velocities, finite profiles, or a current-selection-only vector measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutOverlapCopyTransport

open Classical
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutPhaseVolume
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral

noncomputable section

/-- Explicit ordered O copies imply the diagonal of every affected
original bond class. The residual's auxiliary clocks and radius are only
used to invoke its proved O-branch identity, not imposed on the phases. -/
theorem originalAffectedBondDiagonal_of_overlapCopies
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (copies : ∀ atom : M.Atom, M.atomKind atom = .O →
      (presentations atom).outgoingPhasePair phases =
        (presentations atom).incomingPhasePair phases) :
    OriginalAffectedBondDiagonal hpath selection d phases := by
  apply (consumedBranches_zero_iff_originalAffectedBondDiagonal
    hpath presentations selection 0 (phases, fun _ : M.Atom => 0)).mp
  rintro ⟨atom, branch⟩ member
  have kind := (consumedBranches_spec hpath presentations selection member).1
  rw [branchPrintedResidual_of_overlap presentations 0
    (phases, fun _ : M.Atom => 0) (atom, branch) kind]
  apply sub_eq_zero.mpr
  cases branch with
  | false => exact congrArg Prod.fst (copies atom kind)
  | true => exact congrArg Prod.snd (copies atom kind)

/-- Both O phase copies propagate to either ACTUAL anchored child, with
the original fixed tuple and the exact output integrated coordinates.
This statement is available before choosing any future child cut. -/
theorem anchored_output_overlapCopies
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (copies : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
      (presentations atom).outgoingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
        (presentations atom).incomingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1))
    (side : Bool) :
    let whole := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
    let child := generalCutOutputBranchPresentationFamily data wellFormed selection side whole
    let state := generalCutOutputParameterizedState data wellFormed selection d side
      (generalCutAnchoredParameters data wellFormed selection d originalFixed
        (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1)
      (generalCutOutputIntegratedInput data wellFormed selection d side
        (generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection d input))
    ∀ atom : (generalCutOutputData data wellFormed selection side).incidence.Atom,
      (generalCutOutputData data wellFormed selection side).incidence.atomKind atom = .O →
      (child atom).outgoingPhasePair state.1 = (child atom).incomingPhasePair state.1 := by
  dsimp only
  intro atom kind
  let whole := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
  let state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence :=
    (generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic selection d
      (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2)
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed selection side atom).val
  have originalKind : data.incidence.atomKind originalAtom = .O :=
    (generalCutOutput_atomKind data wellFormed selection side atom).symm.trans kind
  have diagonal := originalAffectedBondDiagonal_of_overlapCopies
    wellFormed.linePathWellFormed selection presentations
    (definition73GlueFixedPhase d data.incidence originalFixed input.1) copies
  have originalPairs := generalCutOriginalBranchPresentation_phasePairs
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
    (presentations originalAtom)
    (definition73GlueFixedPhase d data.incidence originalFixed input.1) diagonal
  have outputPairs := generalCutOutput_phasePairs data wellFormed selection side whole state atom
  have transported := outputPairs.2.trans (originalPairs.2.trans
    ((copies originalAtom originalKind).trans (originalPairs.1.symm.trans outputPairs.1.symm)))
  simpa only [state, whole, generalCutAnchoredOutputState_eq_phaseReader] using transported

end

end Boltzmann.Molecule.GeneralCutOverlapCopyTransport
