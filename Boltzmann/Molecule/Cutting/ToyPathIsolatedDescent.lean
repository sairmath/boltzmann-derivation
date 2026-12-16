module

public import Boltzmann.Molecule.Cutting.ToyPathIsolatedLayer
public import Boltzmann.Molecule.RootDescentLabels

/-!
# The isolated original collision descends into the empty label set

The two retained original lines, 3 and 4, both meet original atom 4.
Ports 16 and 17 give their actual incidence witnesses. Each root therefore
connects through this same atom to the other distinct root; no bond is
introduced in the one-atom component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathIsolated

open ToyLayerChainFixture

noncomputable section

private def firstPort : piece.Port :=
  (raw 2).toyFreePortEquiv atoms |>.symm ⟨⟨16⟩, by rw [source_ports]; simp⟩

private def secondPort : piece.Port :=
  (raw 2).toyFreePortEquiv atoms |>.symm ⟨⟨17⟩, by rw [source_ports]; simp⟩

private theorem first_owner :
    ((raw 2).toyFreeLineEquiv atoms (piece.lineOfEdge (piece.portEdge firstPort))).1 = ⟨3⟩ := by
  rw [RawIncidence.toyFreePiece_lineOfEdge, RawIncidence.toyFreePiece_portEdge]
  have hp : ((raw 2).toyFreePortEquiv atoms firstPort).1 = (⟨16⟩ : (raw 2).Port) :=
    congrArg Subtype.val ((raw 2).toyFreePortEquiv atoms |>.apply_symm_apply _)
  rw [hp]
  rfl

private theorem second_owner :
    ((raw 2).toyFreeLineEquiv atoms (piece.lineOfEdge (piece.portEdge secondPort))).1 = ⟨4⟩ := by
  rw [RawIncidence.toyFreePiece_lineOfEdge, RawIncidence.toyFreePiece_portEdge]
  have hp : ((raw 2).toyFreePortEquiv atoms secondPort).1 = (⟨17⟩ : (raw 2).Port) :=
    congrArg Subtype.val ((raw 2).toyFreePortEquiv atoms |>.apply_symm_apply _)
  rw [hp]
  rfl

private theorem line_port (line : piece.Line) :
    ∃ port : piece.Port, piece.lineOfEdge (piece.portEdge port) = line := by
  have hline := line_source line
  simp only [Finset.mem_insert, Finset.mem_singleton] at hline
  rcases hline with hline | hline
  · refine ⟨firstPort, ?_⟩
    apply (raw 2).toyFreeLine_injective atoms
    exact first_owner.trans hline.symm
  · refine ⟨secondPort, ?_⟩
    apply (raw 2).toyFreeLine_injective atoms
    exact second_owner.trans hline.symm

/-- All original retained lines connect through the same actual atom. -/
theorem lines_connected (first second : piece.Line) :
    piece.LinesConnectedVia piece.atomFinset first second := by
  obtain ⟨p, hp⟩ := line_port first
  obtain ⟨q, hq⟩ := line_port second
  have heq : piece.portAtom p = piece.portAtom q := by
    apply (raw 2).toyFreeAtom_injective atoms
    exact (atom_source _).trans (atom_source _).symm
  refine ⟨piece.portAtom p, piece.portAtom q, Finset.mem_univ _, Finset.mem_univ _,
    ⟨p, rfl, hp⟩, ⟨q, rfl, hq⟩, ?_⟩
  have hsub : (⟨piece.portAtom p, Finset.mem_univ _⟩ : piece.AtomIn piece.atomFinset) =
      ⟨piece.portAtom q, Finset.mem_univ _⟩ := Subtype.ext heq
  rw [hsub]
  exact Relation.EqvGen.refl _

private theorem exists_other_line (line : piece.Line) :
    ∃ other : piece.Line, other ≠ line := by
  have hline := line_source line
  simp only [Finset.mem_insert, Finset.mem_singleton] at hline
  rcases hline with hline | hline
  · refine ⟨piece.lineOfEdge (piece.portEdge secondPort), ?_⟩
    intro heq
    have hsource := congrArg (fun l => ((raw 2).toyFreeLineEquiv atoms l).1) heq
    rw [second_owner, hline] at hsource
    have hval := congrArg (fun l : (raw 2).Line => l.val.val) hsource
    norm_num at hval
  · refine ⟨piece.lineOfEdge (piece.portEdge firstPort), ?_⟩
    intro heq
    have hsource := congrArg (fun l => ((raw 2).toyFreeLineEquiv atoms l).1) heq
    rw [first_owner, hline] at hsource
    have hval := congrArg (fun l : (raw 2).Line => l.val.val) hsource
    norm_num at hval

/-- At any physical singleton layer and label offset, each actual isolated
root meets the other distinct actual root, so the literal target may be empty. -/
theorem singleLayer_descends_empty (k offset : ℕ) :
    Definition514RootDescendsIntoLabels (singleLayerMolecule k offset) ∅ := by
  refine ⟨Finset.empty_subset _, ?_⟩
  intro root _hroot
  obtain ⟨other, hne⟩ := exists_other_line root
  left
  refine ⟨other, ?_, hne, lines_connected root other⟩
  exact ((singleLayerLayers k).mem_rootLines other).mpr
    (singleLayerLayers_all_roots k other)

end

end Boltzmann.Molecule.ToyPathIsolated
