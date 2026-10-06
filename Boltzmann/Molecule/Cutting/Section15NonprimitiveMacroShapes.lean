module

public import Boltzmann.Molecule.Cutting.Section15NonprimitiveSplitting
public import Boltzmann.Molecule.Cutting.Section15GrowthCutElementaryActual
public import Boltzmann.Molecule.Cutting.Section15ClosureCutActual

/-!
# Exact three/two shapes in the actual nonprimitive binary refinement

Source: Lemma 12.6, page 135, as used in Proposition 15.1. The macro is
first cut free, its selected first atom is then cut free, and the second
output is the actual inner fixed remainder. The saved outer remainder
is not used as an inner input and no final extra free cut is inserted.
The original-state port maps prove shape transport; phase/time goodness
is handled separately through common-source readers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- The whole actual current state has exactly its original two shape.
This does not add a free cut of the whole current molecule. -/
theorem section15_current_whole_two (S : Finset M.Atom) {data : MoleculeData}
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    data.incidence.PieceIsTwo Finset.univ Finset.univ ↔ M.PieceIsTwo S S := by
  have sourceC := M.toyRefinementPiece_isCMolecule allC S S
  have reline := toyReline_pieceIsTwo map.atoms map.ports map.edges sourceC (map.isCMolecule sourceC)
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have nested := M.toyRefinementPiece_nested_two path allC
    (B := ∅) (C := S) (Finset.Subset.refl S) (Finset.empty_subset S) (by simp)
  simp only [Finset.map_univ_equiv] at reline
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl S)] at nested
  exact reline.trans nested

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
  (A B : Finset M.Atom) (inside : A ⊆ S) (inner : B ⊆ A)

/-- Selection inside the actual free macro agrees with the same original
selection used by the complete macro executor. -/
theorem section15_nonprimitive_macro_selection :
    (M.toyRefinementAtoms A B).map
      (M.toyCutStateFreeMap S stateMap path allC wf A inside).atoms.toEmbedding =
      data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
        (M.toyCutStateSelection S stateMap B) := by
  let map := M.toyCutStateFreeMap S stateMap path allC wf A inside
  ext atom
  rw [Finset.mem_map_equiv, M.mem_toyRefinementAtoms,
    data.mem_toyCutFreeSelection, M.mem_toyCutStateSelection]
  have decode := M.toyCutStateFreeMap_atom_decode S stateMap path allC wf A inside
    (map.atoms.symm atom)
  change (M.toyFreeAtomEquiv S (stateMap.atoms.symm
    (data.toyCutOutputAtoms wf (M.toyCutStateSelection S stateMap A) true
      (map.atoms (map.atoms.symm atom))).1)).1 = _ at decode
  rw [Equiv.apply_symm_apply] at decode
  exact (congrArg (fun a => a ∈ B) decode).to_iff.symm

include path allC inside inner in
/-- The first inner three-shape is transported on the literal selected
free-macro carrier, using the actual map rather than a shape premise. -/
theorem section15_nonprimitive_macro_three :
    (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.PieceIsThree
      Finset.univ (data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
        (M.toyCutStateSelection S stateMap B)) ↔ M.PieceIsThree S B := by
  let map := M.toyCutStateFreeMap S stateMap path allC wf A inside
  have sourceC := M.toyRefinementPiece_isCMolecule allC S A
  have reline := toyReline_pieceIsThree map.atoms map.ports map.edges sourceC (map.isCMolecule sourceC)
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ (M.toyRefinementAtoms A B)
  have nested := M.toyRefinementPiece_nested_three path allC
    (B := ∅) (C := B) inside (Finset.empty_subset A) (by simpa using inner)
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] at nested
  rw [Finset.map_univ_equiv, M.section15_nonprimitive_macro_selection S stateMap path allC wf A B inside] at reline
  exact reline.trans nested

include path allC inside inner in
/-- The inner fixed remainder has the original state after B is removed,
not the saved outer remainder after A is removed. -/
theorem section15_nonprimitive_macro_remaining_two :
    let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
      (M.toyCutStateSelection S stateMap B)
    (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.PieceIsTwo
      selectedᶜ selectedᶜ ↔ M.PieceIsTwo (S \ B) (A \ B) := by
  let map := M.toyCutStateFreeMap S stateMap path allC wf A inside
  have sourceC := M.toyRefinementPiece_isCMolecule allC S A
  have remaining : (M.toyRefinementAtoms A (A \ B)).map map.atoms.toEmbedding =
      (data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
        (M.toyCutStateSelection S stateMap B))ᶜ := by
    rw [M.toyRefinementAtoms_sdiff, Finset.map_sdiff,
      M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A), Finset.map_univ_equiv]
    rw [M.section15_nonprimitive_macro_selection S stateMap path allC wf A B inside]
    exact (Finset.compl_eq_univ_sdiff _).symm
  have reline := toyReline_pieceIsTwo map.atoms map.ports map.edges sourceC (map.isCMolecule sourceC)
    map.portAtom map.portSide map.portEdge map.edgeForm
    (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A (A \ B))
  rw [remaining] at reline
  exact reline.trans (M.toyRefinementPiece_nested_two path allC inside inner (Finset.Subset.refl _))

end
end Boltzmann.Molecule.RawIncidence
