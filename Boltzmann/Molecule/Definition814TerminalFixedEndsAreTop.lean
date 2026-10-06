module

public import Boltzmann.Molecule.Definition814TerminalNewFixedTop
public import Boltzmann.Molecule.LineTraversalEndFibers
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Actual fixed-output boundary orientation for a terminal all-C cut

For the first fixed-top-only instance of Proposition 8.14, the inherited
original fixed-top condition must be DERIVED on the actual output, not
assumed again. Every actual fixed-output bottom has already been proved
inherited. Its exact edge form excludes fixed status, because a nonempty
original end cannot be both bottom and top. The actual end partition then
places every fixed output edge at the top.

The top-only premise remains an explicit restriction of this first native
composition target, not a claimed property of arbitrary molecules or of
the general distribution-valued operator in Remark 8.15. No fullness,
positivity, kernel support, source identity or endpoint-lifting premise is
added. Original edge and output component identities are preserved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedEndsAreTop

open Classical
open RawIncidence.OvSegment GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalNewFixedTop

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)

local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen false)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)

include hlast allC fixedAreTop

/-- Actual fixed-output bottoms cannot be fixed when the original fixed
ends are all top. The proof retains their derived inherited edge identity. -/
theorem terminalFixed_bottom_not_fixed (bottom : (Fixed).BottomEnd) :
    bottom.val ∉ (Fixed).fixedEndEdges := by
  intro fixed
  obtain ⟨original, inherited⟩ := fixedOutput_bottom_inherited
    data wellFormed schedule last hlast allC bottom
  let restriction := generalCutOutputRealization data wellFormed chosen false
  have form : (Fixed).edgeForm bottom.val = data.incidence.edgeForm original.val := by
    calc
      _ = (Fixed).edgeForm
          (restriction.bottomEndEquiv (restriction.bottomEndEquiv.symm bottom)).val := by
        rw [Equiv.apply_symm_apply]
      _ = (generalCutData data wellFormed chosen).incidence.edgeForm
          (restriction.bottomEndEquiv.symm bottom).val.val := by
        rw [restriction.bottomEndEquiv_edge]
        exact restriction.edgeForm_map _
      _ = data.incidence.edgeForm original.val := by
        change (generalCutData data wellFormed chosen).incidence.edgeForm
          ((generalCutOutputRealization data wellFormed chosen false).bottomEndEquiv.symm
            bottom).val.val = _
        rw [inherited]
        exact generalCutBottomEndEmbedding_form wellFormed.linePathWellFormed
          wellFormed.parentAcyclic chosen original
  have originalForm : data.incidence.edgeForm original.val = .nonemptyEnd .fixed :=
    form.symm.trans (((Fixed).mem_fixedEndEdges bottom.val).mp fixed)
  have originalFixed : original.val ∈ data.incidence.fixedEndEdges :=
    (data.incidence.mem_fixedEndEdges original.val).mpr originalForm
  exact data.incidence.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
    wellFormed.linePathWellFormed.nonemptyEndArity
    (by rw [originalForm]; simp)
    ⟨original.property, fixedAreTop original.val originalFixed⟩

/-- The actual standalone fixed output stays in the fixed-top-only scope.
This is proved from its real end partition and inherited-bottom theorem. -/
theorem terminalFixed_fixedEndsAreTop (edge : (Fixed).Edge)
    (fixed : edge ∈ (Fixed).fixedEndEdges) : (Fixed).IsTopEnd edge := by
  have endEdge : edge ∈ (Fixed).endEdges := by
    rw [RawIncidence.mem_endEdges]
    exact Or.inr (Or.inl (((Fixed).mem_fixedEndEdges edge).mp fixed))
  have ends : edge ∈ (Fixed).bottomEndEdges ∪ (Fixed).topEndEdges := by
    rw [(Fixed).bottomEndEdges_union_topEndEdges fixedPath]
    exact endEdge
  rcases Finset.mem_union.mp ends with bottom | top
  · exact False.elim (terminalFixed_bottom_not_fixed data wellFormed schedule last
      hlast allC fixedAreTop ⟨edge, bottom⟩ fixed)
  · exact top

end

end Boltzmann.Molecule.TerminalFixedEndsAreTop
