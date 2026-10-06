module

public import Boltzmann.Molecule.Definition814TerminalCutSchedule
public import Boltzmann.Molecule.Definition814TerminalFixedLine
public import Boltzmann.Molecule.Definition814TerminalFreeTopInheritance
public import Boltzmann.Molecule.Definition73LiveLineRestriction

/-!
# Actual terminal free-line embedding and genuine local reverse law

Every top of the actual free output is a literal inherited original top.
Original top uniqueness therefore makes the existing old-line projection
injective. This uses terminality but no all-C assumption, and retains the
original empty lines through their actual inherited endpoints.

The free output's existing original-rank schedule has one actual atom.
Its unique index is the proved count cast of zero, and the existing ordered
presentation transports identify its owners and kind with the original
last atom. The genuine reverse local laws then commute with this exact
line restriction, retaining signed time, target spectators and zero mass.

No fullness, contact, positive dimension/radius, prescribed source law or
independent native measure is assumed. Native cut-source composition and
reconstruction of discarded original coordinates remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeLineEmbedding

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment
open GeneralCutRaw GeneralCutInheritedEnds GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFixedLine TerminalFreeTopInheritance
open BackwardPrefixSuccessor LiveLineRestriction

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)

/-- Decode the actual inherited top edge before reading its original
owner; this uses the literal component and general-cut endpoint maps. -/
private theorem outputOldLine_inheritedTop
    (selection : Finset data.incidence.Atom) (side : Bool)
    (top : (generalCutOutputData data wellFormed selection side).incidence.TopEnd)
    (original : data.incidence.TopEnd)
    (inherited :
      ((generalCutOutputRealization data wellFormed selection side).topEndEquiv.symm top).val =
        generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection original) :
    outputOldLine data wellFormed selection side
        ((generalCutOutputData data wellFormed selection side).incidence.lineOfEdge top.val) =
      data.incidence.lineOfEdge original.val := by
  let restriction := generalCutOutputRealization data wellFormed selection side
  have edgeDecode : (restriction.edgeEquiv.symm top.val).val =
      (restriction.topEndEquiv.symm top).val.val := by
    have mapped := restriction.topEndEquiv_edge (restriction.topEndEquiv.symm top)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  rw [outputOldLine_lineOfEdge, edgeDecode]
  change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).lineOfEdge
      (((generalCutOutputRealization data wellFormed selection side).topEndEquiv.symm top).val.val) = _
  rw [inherited]
  exact generalCutRaw_untouched_lineOfEdge wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection
      (generalCutEndUntouched wellFormed.linePathWellFormed selection
        ⟨original.val, ((data.incidence.isTopEnd_iff original.val).mp original.property).1⟩)

variable (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection true)
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)

/-- Equal original owners force equal inherited tops and therefore equal
actual free-output lines. No assumption about the other atoms' kinds is used. -/
theorem terminalFree_outputOldLine_injective
    (hlast : last.val + 1 = data.incidence.atomCount) :
    Function.Injective (outputOldLine data wellFormed selection true) := by
  intro first second same
  let ends := (generalCutOutputData_wellFormed data wellFormed selection true).lineEndWellFormed
  let restriction := generalCutOutputRealization data wellFormed selection true
  obtain ⟨firstOriginal, firstInherited⟩ := freeOutput_top_inherited
    data wellFormed schedule last hlast (ends.topEndOf first)
  obtain ⟨secondOriginal, secondInherited⟩ := freeOutput_top_inherited
    data wellFormed schedule last hlast (ends.topEndOf second)
  have firstOwner : outputOldLine data wellFormed selection true first =
      data.incidence.lineOfEdge firstOriginal.val := by
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using
      outputOldLine_inheritedTop data wellFormed selection true
        (ends.topEndOf first) firstOriginal firstInherited
  have secondOwner : outputOldLine data wellFormed selection true second =
      data.incidence.lineOfEdge secondOriginal.val := by
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using
      outputOldLine_inheritedTop data wellFormed selection true
        (ends.topEndOf second) secondOriginal secondInherited
  have sameOriginalOwner : data.incidence.lineOfEdge firstOriginal.val =
      data.incidence.lineOfEdge secondOriginal.val := firstOwner.symm.trans (same.trans secondOwner)
  have sameOriginal : firstOriginal = secondOriginal := by
    calc
      firstOriginal = wellFormed.lineEndWellFormed.topEndOf
          (data.incidence.lineOfEdge firstOriginal.val) :=
        (wellFormed.lineEndWellFormed.topEndOf_lineOfEdge firstOriginal).symm
      _ = wellFormed.lineEndWellFormed.topEndOf
          (data.incidence.lineOfEdge secondOriginal.val) :=
        congrArg wellFormed.lineEndWellFormed.topEndOf sameOriginalOwner
      _ = secondOriginal := wellFormed.lineEndWellFormed.topEndOf_lineOfEdge secondOriginal
  have sameTop : ends.topEndOf first = ends.topEndOf second := by
    apply restriction.topEndEquiv.symm.injective
    apply Subtype.ext
    exact firstInherited.trans ((congrArg
      (generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection) sameOriginal).trans secondInherited.symm)
  have owners := congrArg (fun top : (Free).TopEnd => (Free).lineOfEdge top.val) sameTop
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- The free embedding is exactly the existing original owner projection,
not a newly chosen map on equally sized line carriers. -/
def terminalFreeLineEmbedding (hlast : last.val + 1 = data.incidence.atomCount) :
    (Free).Line ↪ data.incidence.Line where
  toFun := outputOldLine data wellFormed selection true
  inj' := terminalFree_outputOldLine_injective data wellFormed schedule last hlast

/-- Every free line's actual top decodes to the same inherited original
top of its embedded owner, including the top of each empty line. -/
theorem terminalFreeLineEmbedding_topEnd
    (hlast : last.val + 1 = data.incidence.atomCount) (line : (Free).Line) :
    ((generalCutOutputRealization data wellFormed selection true).topEndEquiv.symm
      ((generalCutOutputData_wellFormed data wellFormed selection true).lineEndWellFormed.topEndOf line)).val =
      generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection (wellFormed.lineEndWellFormed.topEndOf
          (terminalFreeLineEmbedding data wellFormed schedule last hlast line)) := by
  let ends := (generalCutOutputData_wellFormed data wellFormed selection true).lineEndWellFormed
  obtain ⟨original, inherited⟩ := freeOutput_top_inherited
    data wellFormed schedule last hlast (ends.topEndOf line)
  have owner : terminalFreeLineEmbedding data wellFormed schedule last hlast line =
      data.incidence.lineOfEdge original.val := by
    change outputOldLine data wellFormed selection true line = _
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using
      outputOldLine_inheritedTop data wellFormed selection true
        (ends.topEndOf line) original inherited
  rw [owner, wellFormed.lineEndWellFormed.topEndOf_lineOfEdge]
  exact inherited

/-- Existing original-to-whole and whole-to-free ordered-port transports. -/
def terminalFreePresentations
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    (Free).Definition73AtomBranchPresentationFamily :=
  generalCutOutputBranchPresentationFamily data wellFormed selection true
    (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations)

/-- The unique ACTUAL free schedule slot has the original last atom's
ordered owners; the count cast changes no port order or atom identity. -/
theorem terminalFree_owners
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    let owners := actualBottomOwnerPair freeSchedule
      (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
    (terminalFreeLineEmbedding data wellFormed schedule last hlast owners.1,
      terminalFreeLineEmbedding data wellFormed schedule last hlast owners.2) =
      actualBottomOwnerPair schedule presentations last := by
  have owners := outputOldLine_originalPresentation_bottomOwners data wellFormed selection true
    presentations ((freeSchedule).atomAt freeIndex)
  dsimp only at owners
  rw [terminalFreeSchedule_originalAtom data wellFormed schedule last] at owners
  simpa only [terminalFreeLineEmbedding, Function.Embedding.coeFn_mk,
    terminalFreePresentations, actualBottomOwnerPair] using owners

/-- The actual sole free atom retains the original kind, C or O. -/
theorem terminalFree_kind :
    data.incidence.atomKind (schedule.atomAt last) =
      (Free).atomKind ((freeSchedule).atomAt freeIndex) := by
  rw [generalCutOutput_atomKind]
  change data.incidence.atomKind (schedule.atomAt last) = data.incidence.atomKind
    (generalCutOutputAtomEquiv data wellFormed selection true ((freeSchedule).atomAt freeIndex)).val
  rw [terminalFreeSchedule_originalAtom data wellFormed schedule last]

/-- Exact restriction of the ORIGINAL terminal reverse step to the free
output's OWN reverse step. The true local fiber, signed time, every retained
line and possible zero mass are kept; no native source is substituted. -/
theorem terminalFree_actualReverseLiveKernel_map {d : ℕ}
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence) :
    (actualReverseLiveKernel schedule wellFormed.linePathWellFormed presentations last
        epsilon top).map
        (stepRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast)) =
      actualReverseLiveKernel freeSchedule freePath
        (terminalFreePresentations data wellFormed schedule last presentations) freeIndex epsilon
        (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top) :=
  actualReverseLiveKernel_map_restrict
    (terminalFreeLineEmbedding data wellFormed schedule last hlast)
    schedule wellFormed.linePathWellFormed presentations last freeSchedule freePath
    (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
    (terminalFree_owners data wellFormed schedule last hlast presentations)
    (terminalFree_kind data wellFormed schedule last) epsilon top

end

end Boltzmann.Molecule.TerminalFreeLineEmbedding
