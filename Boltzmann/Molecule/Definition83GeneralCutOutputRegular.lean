module

public import Boltzmann.Molecule.Definition83GeneralCutComponents
public import Boltzmann.Molecule.Definition83GeneralCutRegular

/-!
# Regularity of the actual standalone general-cut outputs

Locked paper: Definition 8.2, page 68, and Lemma 8.5 with its proof,
pages 69--70. A fixed end at an O-atom must have a serial free partner.

First prove regularity for any genuine complete-component restriction.
The source's serial free partner is retained because the two edges really
meet at the same atom and therefore belong to the same complete EDGE
component. Exact incidence, line ownership and forms then transport the
simple pair. No output-regularity or retained-partner premise is assumed.

Apply this theorem to the separately constructed whole general cut and
the derived canonical standalone output realizations. Both free and fixed
outputs are covered, including empty components. These are regularity
theorems only: internal-link restriction does not supply a linked
disjoint-union isomorphism, and no operator or integral identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutOutputRegular

noncomputable section

variable {source target : MoleculeData}
variable {components : Finset source.incidence.MoleculeComponent}

/-- Exact component restriction preserves and reflects unoriented serial
pairs, using the existing exact oriented seriality bridge. -/
theorem componentRestriction_serialPairAt_iff
    (realization : ComponentRestrictionRealization source target components)
    (atom : ComponentRestrictionAtom source components)
    (first second : ComponentRestrictionEdge source components) :
    target.incidence.SerialPairAt (realization.atomEquiv atom)
      (realization.edgeEquiv first) (realization.edgeEquiv second) ↔
        source.incidence.SerialPairAt atom.val first.val second.val := by
  unfold RawIncidence.SerialPairAt
  rw [realization.serialAt_iff atom first second, realization.serialAt_iff atom second first]

/-- Regularity descends to a genuine complete-component restriction. The
free partner is retained by its actual common-atom incidence with the fixed
edge, not by an independently assumed output property. -/
theorem isRegular_of_componentRestriction
    (realization : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular) : target.incidence.IsRegular := by
  intro targetAtom targetKind targetEdge targetFixed
  obtain ⟨atom, rfl⟩ := realization.atomEquiv.surjective targetAtom
  obtain ⟨edge, rfl⟩ := realization.edgeEquiv.surjective targetEdge
  have sourceKind : source.incidence.atomKind atom.val = .O :=
    (realization.atomKind_map atom).symm.trans targetKind
  have sourceFixed : source.incidence.IsFixedEndAt atom.val edge.val := by
    refine ⟨?_, (realization.edgeForm_map edge).symm.trans targetFixed.2⟩
    obtain ⟨port, atomEq, edgeEq⟩ :=
      (target.incidence.mem_edgesAtAtom _ _).mp targetFixed.1
    have targetIncident : target.incidence.EdgeAtAtomOnSide (realization.atomEquiv atom)
        (target.incidence.portSide port) (realization.edgeEquiv edge) :=
      (target.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, atomEq, rfl, edgeEq⟩
    have sourceIncident :=
      (realization.edgeAtAtomOnSide_iff atom (target.incidence.portSide port) edge).mp targetIncident
    obtain ⟨originalPort, originalAtom, _, originalEdge⟩ :=
      (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp sourceIncident
    exact (source.incidence.mem_edgesAtAtom _ _).mpr
      ⟨originalPort, originalAtom, originalEdge⟩
  obtain ⟨freeEdge, _, freeForm, serial⟩ := regular atom.val sourceKind edge.val sourceFixed
  have sameComponent : source.incidence.SameMoleculeComponent edge.val freeEdge := by
    rcases serial with forward | backward
    · exact Relation.EqvGen.rel _ _ ⟨atom.val, .bottom, .top, forward.1, forward.2.1⟩
    · exact Relation.EqvGen.rel _ _ ⟨atom.val, .top, .bottom, backward.2.1, backward.1⟩
  let retainedFree : ComponentRestrictionEdge source components :=
    edge.ofSameMoleculeComponent freeEdge sameComponent
  refine ⟨realization.edgeEquiv retainedFree, targetFixed.2, ?_, ?_⟩
  · exact (realization.edgeForm_map retainedFree).trans freeForm
  · exact (componentRestriction_serialPairAt_iff realization atom edge retainedFree).mpr serial

open RawIncidence.OvSegment.GeneralCutRegular
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

/-- Lemma 8.5's cut regularity for each actual standalone output. Source
well-formedness and source regularity are the only structural premises;
the whole cut and both standalone certificates have already been derived. -/
theorem generalCutOutputData_isRegular
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom) (regular : data.incidence.IsRegular)
    (side : Bool) :
    (generalCutOutputData data wellFormed selection side).incidence.IsRegular := by
  apply isRegular_of_componentRestriction
    (generalCutOutputRealization data wellFormed selection side)
  exact generalCutIncidence_isRegular wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection regular

end
end Boltzmann.Molecule.GeneralCutOutputRegular
