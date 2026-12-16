module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionLineGraph

/-!
# Exact particle restriction after proving omitted lines atom-free

For an original particle set containing every atom-bearing line, reuse the
canonical COMPLETE component restriction. Its retained line carrier is
exactly the specified set, including all chosen empty lines. Every original
atom is retained. A line outside that set has an actual original empty edge.

The proof uses existing complete-component/line-graph correspondence and
the existing isolation theorem for atom-free lines. No new restriction
constructor, component-closure assumption, or deletion of a chosen empty
line is introduced. Actual local histories are handled separately by the
existing state pullback and associated-history construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Classical
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (keep : Finset data.incidence.Line)

/-- Select exactly the complete components reached by the original kept
particle identities, without replacing the canonical component carrier. -/
def atomFreeSpectatorRestrictionComponents : Finset data.incidence.MoleculeComponent :=
  keep.image (data.incidence.moleculeComponentOfLine wellFormed.lineEndWellFormed)

variable (allIncident : ∀ atom line, data.incidence.AtomOnLine atom line → line ∈ keep)

include allIncident

private theorem outside_atomsOnLine_eq_empty (line : data.incidence.Line)
    (outside : line ∉ keep) : data.incidence.atomsOnLine line = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro atom member
  exact outside (allIncident atom line ((data.incidence.mem_atomsOnLine line atom).mp member))

/-- A complete-component selection along this particle set retains exactly
its literal lines. Existing empty-line isolation prevents extra spectators. -/
theorem mem_atomFreeSpectatorRestrictionLines_iff (line : data.incidence.Line) :
    line ∈ data.linesInMoleculeComponents wellFormed.lineEndWellFormed
        (data.atomFreeSpectatorRestrictionComponents wellFormed keep) ↔ line ∈ keep := by
  rw [data.mem_linesInMoleculeComponents_iff]
  change data.incidence.moleculeComponentOfLine wellFormed.lineEndWellFormed line ∈
    keep.image (data.incidence.moleculeComponentOfLine wellFormed.lineEndWellFormed) ↔ line ∈ keep
  constructor
  · intro member
    by_contra outside
    obtain ⟨other, retained, same⟩ := Finset.mem_image.mp member
    have connected := (data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
      wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
      wellFormed.atomsHaveTwoBottomPorts line other).mpr same.symm
    have equal := data.incidence.eq_of_sameComponent_of_atomsOnLine_eq_empty
      wellFormed.atomsHaveTwoBottomPorts connected
        (Or.inl (outside_atomsOnLine_eq_empty data keep allIncident line outside))
    exact outside (equal.symm ▸ retained)
  · intro retained
    exact Finset.mem_image.mpr ⟨line, retained, rfl⟩

/-- Every original atom survives this restriction, with a genuine original
bottom port witnessing membership in a selected complete component. -/
theorem mem_atomFreeSpectatorRestrictionAtoms (atom : data.incidence.Atom) :
    atom ∈ data.atomsInMoleculeComponents
      (data.atomFreeSpectatorRestrictionComponents wellFormed keep) := by
  let port := (data.incidence.bottomPortPair wellFormed.atomsHaveTwoBottomPorts atom).first
  have atPort := (data.incidence.bottomPortPair wellFormed.atomsHaveTwoBottomPorts atom).first_mem
  have atAtom := (data.incidence.mem_bottomPortsAt atom port).mp atPort
  let edge := data.incidence.portEdge port
  have ownerKept := allIncident atom (data.incidence.lineOfEdge edge)
    ⟨port, atAtom.1, rfl⟩
  apply (data.mem_atomsInMoleculeComponents_iff _ atom).mpr
  refine ⟨edge, .bottom, ?_, ?_⟩
  · change data.incidence.moleculeComponentOfEdge edge ∈
      keep.image (data.incidence.moleculeComponentOfLine wellFormed.lineEndWellFormed)
    rw [data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      wellFormed.linePathWellFormed (data.incidence.lineOfEdge edge) edge rfl]
    exact Finset.mem_image.mpr ⟨data.incidence.lineOfEdge edge, ownerKept, rfl⟩
  · exact (data.incidence.edgeAtAtomOnSide_iff atom .bottom edge).mpr
      ⟨port, atAtom.1, atAtom.2, rfl⟩

/-- The canonical target's full line carrier is exactly the specified
original particle subtype, including its selected empty lines. -/
def atomFreeSpectatorRestrictionLineEquiv :
    (componentRestrictionData data wellFormed
      (data.atomFreeSpectatorRestrictionComponents wellFormed keep)).incidence.Line ≃
        {line : data.incidence.Line // line ∈ keep} :=
  (componentRestrictionLineNaming data wellFormed
    (data.atomFreeSpectatorRestrictionComponents wellFormed keep)).symm.trans
      { toFun := fun line => ⟨line.1,
          (data.mem_atomFreeSpectatorRestrictionLines_iff wellFormed keep allIncident line.1).mp line.2⟩
        invFun := fun line => ⟨line.1,
          (data.mem_atomFreeSpectatorRestrictionLines_iff wellFormed keep allIncident line.1).mpr line.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- The canonical target has every original atom exactly once. It only
removes proved atom-free spectators outside the specified particle set. -/
def atomFreeSpectatorRestrictionAtomEquiv :
    data.incidence.Atom ≃
      (componentRestrictionData data wellFormed
        (data.atomFreeSpectatorRestrictionComponents wellFormed keep)).incidence.Atom where
  toFun atom := componentRestrictionAtomNaming data
    (data.atomFreeSpectatorRestrictionComponents wellFormed keep)
      ⟨atom, data.mem_atomFreeSpectatorRestrictionAtoms wellFormed keep allIncident atom⟩
  invFun atom := ((componentRestrictionAtomNaming data
    (data.atomFreeSpectatorRestrictionComponents wellFormed keep)).symm atom).1
  left_inv atom := congrArg Subtype.val
    ((componentRestrictionAtomNaming data
      (data.atomFreeSpectatorRestrictionComponents wellFormed keep)).symm_apply_apply
        ⟨atom, data.mem_atomFreeSpectatorRestrictionAtoms wellFormed keep allIncident atom⟩)
  right_inv atom := (componentRestrictionAtomNaming data
    (data.atomFreeSpectatorRestrictionComponents wellFormed keep)).apply_symm_apply atom

/-- Each omitted line is certified by its actual original empty bottom
edge; this does not erase any empty line belonging to the kept carrier. -/
theorem outside_atomFreeSpectatorRestriction_empty
    (line : data.incidence.Line) (outside : line ∉ keep) :
    data.incidence.edgeForm (wellFormed.lineEndWellFormed.bottomEndOf line).1 = .emptyEnd :=
  data.incidence.bottom_emptyEnd_of_atomsOnLine_eq_empty wellFormed.linePathWellFormed line
    (outside_atomsOnLine_eq_empty data keep allIncident line outside)

end
end Boltzmann.Molecule.MoleculeData
