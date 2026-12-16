module

public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors

/-!
# Actual general-cut output line projection to original owner labels

The map is built from the literal complete-component realization and the
proved serial-component old-line reader. Its action on every actual port
is the original port's owner. The existing ordered-presentation transports
therefore give exact original ordered owners without an alignment premise.

This is deliberately a projection, NOT an injection claim. A general cut
can fragment one original line. Terminal all-C fixed-output injectivity
still requires the separate theorem that every bottom end of that output
is inherited; no connected-fiber premise is silently assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedLine

open Classical
open RawIncidence.OvSegment
open GeneralCutRaw GeneralCutLinePath GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)

local notation "Original" => data.incidence
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)

/-- Decode the actual retained whole-cut line and then its original owner.
Different fragments are not asserted distinct at this stage. -/
def outputOldLine (line : (Out).Line) : (Original).Line :=
  (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).toyCutRelineOldLine
      ((generalCutOutputRealization data wellFormed selection side).lineEquiv.symm line).val

/-- The projection reads the old owner of the same decoded actual edge. -/
theorem outputOldLine_lineOfEdge (edge : (Out).Edge) :
    outputOldLine data wellFormed selection side ((Out).lineOfEdge edge) =
      (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).lineOfEdge
          ((generalCutOutputRealization data wellFormed selection side).edgeEquiv.symm edge).val := by
  let restriction := generalCutOutputRealization data wellFormed selection side
  have retainedLine :
      (restriction.edgeEquiv.symm edge).line restriction.sourceWellFormed =
        restriction.lineEquiv.symm ((Out).lineOfEdge edge) := by
    apply restriction.lineEquiv.injective
    rw [← restriction.lineOfEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have sourceLine :
      (restriction.lineEquiv.symm ((Out).lineOfEdge edge)).val =
        (Whole).lineOfEdge (restriction.edgeEquiv.symm edge).val :=
    (congrArg Subtype.val retainedLine).symm
  unfold outputOldLine
  change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).toyCutRelineOldLine (restriction.lineEquiv.symm ((Out).lineOfEdge edge)).val = _
  rw [sourceLine]
  exact (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).toyCutRelineOldLine_lineOfEdge _

/-- At each actual output port the projected owner is literally the
original owner's line, including on affected and inherited edges alike. -/
theorem outputOldLine_port (port : (Out).Port) :
    outputOldLine data wellFormed selection side ((Out).lineOfEdge ((Out).portEdge port)) =
      (Original).lineOfEdge ((Original).portEdge
        ((generalCutOutputRealization data wellFormed selection side).portEquiv.symm port).val) := by
  let restriction := generalCutOutputRealization data wellFormed selection side
  have retainedEdge :
      restriction.edgeEquiv.symm ((Out).portEdge port) =
        (restriction.portEquiv.symm port).edge := by
    apply restriction.edgeEquiv.injective
    rw [Equiv.apply_symm_apply, ← restriction.portEdge_map, Equiv.apply_symm_apply]
  have sourceEdge :
      (restriction.edgeEquiv.symm ((Out).portEdge port)).val =
        (Whole).portEdge (restriction.portEquiv.symm port).val :=
    congrArg Subtype.val retainedEdge
  rw [outputOldLine_lineOfEdge]
  change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).lineOfEdge (restriction.edgeEquiv.symm ((Out).portEdge port)).val = _
  rw [sourceEdge]
  exact generalCutRaw_port_oldLine wellFormed.linePathWellFormed wellFormed.parentAcyclic
    selection (restriction.portEquiv.symm port).val

/-- Applying the EXISTING original-to-cut and cut-to-output presentation
constructors preserves both ordered owners through the actual projection.
No new choice of branch order or owner-alignment assumption is introduced. -/
theorem outputOldLine_originalPresentation_bottomOwners
    (presentations : (Original).Definition73AtomBranchPresentationFamily)
    (atom : (Out).Atom) :
    let target := generalCutOutputBranchPresentationFamily data wellFormed selection side
      (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations) atom
    let original := presentations
      (generalCutOutputAtomEquiv data wellFormed selection side atom).val
    (outputOldLine data wellFormed selection side
        ((Out).lineOfEdge ((Out).portEdge target.bottomFirst)),
      outputOldLine data wellFormed selection side
        ((Out).lineOfEdge ((Out).portEdge target.bottomSecond))) =
    ((Original).lineOfEdge ((Original).portEdge original.bottomFirst),
      (Original).lineOfEdge ((Original).portEdge original.bottomSecond)) := by
  dsimp only
  let restriction := generalCutOutputRealization data wellFormed selection side
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
  let target := generalCutOutputBranchPresentationFamily data wellFormed selection side
    wholePresentations atom
  let original := presentations
    (generalCutOutputAtomEquiv data wellFormed selection side atom).val
  have direct := restriction.targetAtomBranchPresentation_source_direct
    (wholePresentations (generalCutOutputAtomEquiv data wellFormed selection side atom).val)
  have first : (restriction.portEquiv.symm target.bottomFirst).val = original.bottomFirst :=
    direct.1
  have second : (restriction.portEquiv.symm target.bottomSecond).val = original.bottomSecond :=
    direct.2.1
  change
    (outputOldLine data wellFormed selection side ((Out).lineOfEdge ((Out).portEdge target.bottomFirst)),
      outputOldLine data wellFormed selection side ((Out).lineOfEdge ((Out).portEdge target.bottomSecond))) =
    ((Original).lineOfEdge ((Original).portEdge original.bottomFirst),
      (Original).lineOfEdge ((Original).portEdge original.bottomSecond))
  rw [outputOldLine_port, outputOldLine_port, first, second]

end

end Boltzmann.Molecule.TerminalFixedLine
