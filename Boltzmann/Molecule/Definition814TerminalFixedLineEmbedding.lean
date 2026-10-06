module

public import Boltzmann.Molecule.Definition814TerminalCutSchedule
public import Boltzmann.Molecule.Definition814TerminalFixedLine
public import Boltzmann.Molecule.Definition814TerminalNewFixedTop
public import Boltzmann.Molecule.Definition73BackwardPrefixRestriction

/-!
# Actual retained-line embedding for a terminal all-C fixed output

Every fixed-output bottom is proved inherited by the actual cut geometry.
Original bottom uniqueness therefore makes the existing old-line projection
injective. The embedding uses that SAME projection, not chosen same-size
carriers. Its bottom-end readback retains the literal original end identity.

The existing original-port presentation transport and original-rank output
schedule supply the exact ordered-owner and kind premises for backward
prefix restriction. There is no inherited-bottom, source equality, fullness,
contact, positivity or nonempty-carrier assumption. Kernel comparison and
native cut-source assembly remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedLineEmbedding

open Classical
open RawIncidence.OvSegment
open GeneralCutRaw GeneralCutInheritedEnds GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFixedLine TerminalNewFixedTop
open BackwardPrefixSuccessor

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)

/-- The actual edge decoder of an inherited output bottom reads its
original owner, before any injectivity statement is made. -/
private theorem outputOldLine_inheritedBottom
    (selection : Finset data.incidence.Atom) (side : Bool)
    (bottom : (generalCutOutputData data wellFormed selection side).incidence.BottomEnd)
    (original : data.incidence.BottomEnd)
    (inherited :
      ((generalCutOutputRealization data wellFormed selection side).bottomEndEquiv.symm
        bottom).val =
      generalCutBottomEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection original) :
    outputOldLine data wellFormed selection side
        ((generalCutOutputData data wellFormed selection side).incidence.lineOfEdge bottom.val) =
      data.incidence.lineOfEdge original.val := by
  let restriction := generalCutOutputRealization data wellFormed selection side
  have edgeDecode : (restriction.edgeEquiv.symm bottom.val).val =
      (restriction.bottomEndEquiv.symm bottom).val.val := by
    have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm bottom)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  rw [outputOldLine_lineOfEdge, edgeDecode]
  change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).lineOfEdge
      (((generalCutOutputRealization data wellFormed selection side).bottomEndEquiv.symm
        bottom).val.val) = _
  rw [inherited]
  exact generalCutRaw_untouched_lineOfEdge wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection
      (generalCutEndUntouched wellFormed.linePathWellFormed selection
        ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩)

variable (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- Distinct actual fixed-output lines cannot be fragments of one original
line: their inherited original bottoms would then be the same unique end. -/
theorem terminalFixed_outputOldLine_injective
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C) :
    Function.Injective (outputOldLine data wellFormed selection false) := by
  intro first second same
  let ends := (generalCutOutputData_wellFormed data wellFormed selection false).lineEndWellFormed
  let restriction := generalCutOutputRealization data wellFormed selection false
  obtain ⟨firstOriginal, firstInherited⟩ := fixedOutput_bottom_inherited
    data wellFormed schedule last hlast allC (ends.bottomEndOf first)
  obtain ⟨secondOriginal, secondInherited⟩ := fixedOutput_bottom_inherited
    data wellFormed schedule last hlast allC (ends.bottomEndOf second)
  have firstOwner : outputOldLine data wellFormed selection false first =
      data.incidence.lineOfEdge firstOriginal.val := by
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using
      outputOldLine_inheritedBottom data wellFormed selection false
        (ends.bottomEndOf first) firstOriginal firstInherited
  have secondOwner : outputOldLine data wellFormed selection false second =
      data.incidence.lineOfEdge secondOriginal.val := by
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using
      outputOldLine_inheritedBottom data wellFormed selection false
        (ends.bottomEndOf second) secondOriginal secondInherited
  have sameOriginalOwner : data.incidence.lineOfEdge firstOriginal.val =
      data.incidence.lineOfEdge secondOriginal.val := firstOwner.symm.trans (same.trans secondOwner)
  have sameOriginal : firstOriginal = secondOriginal := by
    calc
      firstOriginal = wellFormed.lineEndWellFormed.bottomEndOf
          (data.incidence.lineOfEdge firstOriginal.val) :=
        (wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge firstOriginal).symm
      _ = wellFormed.lineEndWellFormed.bottomEndOf
          (data.incidence.lineOfEdge secondOriginal.val) :=
        congrArg wellFormed.lineEndWellFormed.bottomEndOf sameOriginalOwner
      _ = secondOriginal := wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge secondOriginal
  have sameBottom : ends.bottomEndOf first = ends.bottomEndOf second := by
    apply restriction.bottomEndEquiv.symm.injective
    apply Subtype.ext
    exact firstInherited.trans ((congrArg
      (generalCutBottomEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection) sameOriginal).trans secondInherited.symm)
  have owners := congrArg (fun bottom : (Fixed).BottomEnd =>
    (Fixed).lineOfEdge bottom.val) sameBottom
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using owners

/-- The exact old-line projection is now an embedding, on the actual
fixed carrier, including when that carrier is empty. -/
def terminalFixedLineEmbedding
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C) :
    (Fixed).Line ↪ data.incidence.Line where
  toFun := outputOldLine data wellFormed selection false
  inj' := terminalFixed_outputOldLine_injective data wellFormed schedule last hlast allC

/-- Literal bottom-end readback for the embedded original line. This is
stronger than equal cardinalities or a bottom-coordinate enumeration. -/
theorem terminalFixedLineEmbedding_bottomEnd
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (line : (Fixed).Line) :
    ((generalCutOutputRealization data wellFormed selection false).bottomEndEquiv.symm
      ((generalCutOutputData_wellFormed data wellFormed selection false).lineEndWellFormed.bottomEndOf line)).val =
      generalCutBottomEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection (wellFormed.lineEndWellFormed.bottomEndOf
          (terminalFixedLineEmbedding data wellFormed schedule last hlast allC line)) := by
  let ends := (generalCutOutputData_wellFormed data wellFormed selection false).lineEndWellFormed
  obtain ⟨original, inherited⟩ := fixedOutput_bottom_inherited
    data wellFormed schedule last hlast allC (ends.bottomEndOf line)
  have owner : terminalFixedLineEmbedding data wellFormed schedule last hlast allC line =
      data.incidence.lineOfEdge original.val := by
    change outputOldLine data wellFormed selection false line = _
    simpa only [
      RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using
      outputOldLine_inheritedBottom data wellFormed selection false
        (ends.bottomEndOf line) original inherited
  rw [owner, wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]
  exact inherited

/-- Use the existing two presentation transports, preserving the original
four ports and their order rather than choosing a new branch convention. -/
def terminalFixedPresentations
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    (Fixed).Definition73AtomBranchPresentationFamily :=
  generalCutOutputBranchPresentationFamily data wellFormed selection false
    (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations)

/-- Exact ordered-owner alignment at every original strict-prefix index.
The target index is only the proved atom-count cast, never a permutation. -/
theorem terminalFixed_prefix_owners
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (position : Fin last.val) :
    let targetIndex := Fin.cast (terminalFixed_atomCount data wellFormed schedule last hlast).symm
      position
    let targetOwners := actualBottomOwnerPair
      (terminalOutputSchedule data wellFormed schedule last false)
      (terminalFixedPresentations data wellFormed schedule last presentations) targetIndex
    (terminalFixedLineEmbedding data wellFormed schedule last hlast allC targetOwners.1,
      terminalFixedLineEmbedding data wellFormed schedule last hlast allC targetOwners.2) =
      actualBottomOwnerPair schedule presentations
        ⟨position.val, Nat.lt_trans position.isLt last.isLt⟩ := by
  let targetIndex := Fin.cast (terminalFixed_atomCount data wellFormed schedule last hlast).symm
    position
  have owners := outputOldLine_originalPresentation_bottomOwners data wellFormed selection false
    presentations ((terminalOutputSchedule data wellFormed schedule last false).atomAt targetIndex)
  dsimp only at owners
  rw [terminalFixedSchedule_originalAtom data wellFormed schedule last hlast] at owners
  simpa only [terminalFixedLineEmbedding, Function.Embedding.coeFn_mk,
    terminalFixedPresentations, actualBottomOwnerPair, targetIndex, Fin.val_cast]
    using owners

/-- Atom-kind alignment is inherited from the actual component realization
and the exact original schedule index, independently of local measures. -/
theorem terminalFixed_prefix_kind
    (hlast : last.val + 1 = data.incidence.atomCount)
    (position : Fin last.val) :
    data.incidence.atomKind
        (schedule.atomAt ⟨position.val, Nat.lt_trans position.isLt last.isLt⟩) =
      (Fixed).atomKind ((terminalOutputSchedule data wellFormed schedule last false).atomAt
        (Fin.cast (terminalFixed_atomCount data wellFormed schedule last hlast).symm position)) := by
  rw [generalCutOutput_atomKind]
  change data.incidence.atomKind
      (schedule.atomAt ⟨position.val, Nat.lt_trans position.isLt last.isLt⟩) =
    data.incidence.atomKind
      (generalCutOutputAtomEquiv data wellFormed selection false
        ((terminalOutputSchedule data wellFormed schedule last false).atomAt
          (Fin.cast (terminalFixed_atomCount data wellFormed schedule last hlast).symm position))).val
  rw [terminalFixedSchedule_originalAtom data wellFormed schedule last hlast]
  simp only [Fin.val_cast]

end

end Boltzmann.Molecule.TerminalFixedLineEmbedding
