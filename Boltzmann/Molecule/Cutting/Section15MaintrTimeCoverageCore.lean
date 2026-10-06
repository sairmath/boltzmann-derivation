module

public import Boltzmann.Molecule.Cutting.Section15ARepairNativeTree
public import Boltzmann.Molecule.Cutting.Section15RepairedATraceShapes

/-!
# Actual leaf atom/time witnesses for native macros

Source: Definition 8.16 and the chronological witness in Definition 9.4.
Every root atom survives in exactly one branch at each actual cut. The
constructed leaf reads its original root time for every source point.
Elementary output shapes, when established by a caller, then provide
actual nonfixed ports. No witness list or time coverage is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- Each root atom has an actual descendant leaf atom with its literal
composed reader time. Both emitted and retained fixed leaves are included. -/
theorem Section15NativeCutTree.section15Maintr_atom_time_witness
    {source : RawIncidence} {d : ℕ} {root : ToyCutReadOutput source d}
    (tree : Section15NativeCutTree source d root)
    (wf : root.1.WellFormed) (allC : root.1.IsCMolecule)
    (atom : root.1.incidence.Atom) :
    ∃ leaf ∈ tree.leaves, leaf.1.WellFormed ∧ leaf.1.IsCMolecule ∧
      ∃ actual : leaf.1.incidence.Atom,
        ∀ z, (leaf.2 z).2 actual = (root.2 z).2 atom := by
  induction tree with
  | leaf output => exact ⟨output, List.mem_singleton_self _, wf, allC, atom, fun _ => rfl⟩
  | @cut output cutWF A free fixed freeIH fixedIH =>
    by_cases chosen : atom ∈ A
    · let copied := (output.1.toyCutOutputAtoms cutWF A true).symm
        ⟨atom, decide_eq_true chosen⟩
      obtain ⟨leaf, member, leafWF, leafC, actual, times⟩ := freeIH
        (output.1.toyCutOutput_wellFormed cutWF A true)
        (output.1.toyCutOutput_isCMolecule cutWF A true allC) copied
      refine ⟨leaf, List.mem_append_left _ member, leafWF, leafC, actual, ?_⟩
      intro z
      simpa only [Function.comp_apply, MoleculeData.toyCutOutputReader, copied,
        Equiv.apply_symm_apply] using times z
    · let copied := (output.1.toyCutOutputAtoms cutWF A false).symm
        ⟨atom, decide_eq_false chosen⟩
      obtain ⟨leaf, member, leafWF, leafC, actual, times⟩ := fixedIH
        (output.1.toyCutOutput_wellFormed cutWF A false)
        (output.1.toyCutOutput_isCMolecule cutWF A false allC) copied
      refine ⟨leaf, List.mem_append_right _ member, leafWF, leafC, actual, ?_⟩
      intro z
      simpa only [Function.comp_apply, MoleculeData.toyCutOutputReader, copied,
        Equiv.apply_symm_apply] using times z

namespace RawIncidence
variable (M : RawIncidence)

/-- On the actual free macro tree, each selected original atom is read
at an actual nonfixed leaf port. The saved OUTER fixed remainder is not
among these outputs; the genuine INNER fixed remainder is included. -/
theorem section15Maintr_macro_time_coverage
    (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (allC : M.IsCMolecule) (wf : data.WellFormed) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    (A : Finset M.Atom) (inside : A ⊆ S) (inner : List (Finset data.incidence.Atom))
    (elementary : ∀ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap A) inner M d reader).1,
      output.1.incidence.PieceIsElementary Finset.univ Finset.univ) :
    ∀ q ∈ A, ∃ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap A) inner M d reader).1,
      ∃ p : output.1.incidence.Port,
        (output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd .free ∨
          output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .bond) ∧
        ∀ z, (output.2 z).2 (output.1.incidence.portAtom p) = z.2 q := by
  intro q member
  let actual := stateMap.atoms ((M.toyFreeAtomEquiv S).symm ⟨q, inside member⟩)
  have chosen : actual ∈ M.toyCutStateSelection S stateMap A := by
    apply (M.mem_toyCutStateSelection S stateMap A actual).mpr
    simpa only [actual, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using member
  let freeAtom := (data.toyCutOutputAtoms wf (M.toyCutStateSelection S stateMap A) true).symm
    ⟨actual, decide_eq_true chosen⟩
  let tree := data.section15ARepairFreeTree wf (M.toyCutStateSelection S stateMap A)
    inner M d reader
  have currentC := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
  obtain ⟨output, emitted, outputWF, outputC, atom, reads⟩ :=
    tree.section15Maintr_atom_time_witness
      (data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true)
      (data.toyCutOutput_isCMolecule wf (M.toyCutStateSelection S stateMap A) true currentC)
      freeAtom
  rw [MoleculeData.section15ARepairFreeTree_leaves] at emitted
  have positive := section15_elementary_degree_positive (elementary output emitted) (Finset.mem_univ atom)
  obtain ⟨port, atAtom, form⟩ := section15_native_nonfixed_port_of_degree outputWF outputC atom positive
  refine ⟨output, emitted, port, form, ?_⟩
  intro z
  rw [atAtom]
  have copied : (output.2 z).2 atom = (reader z).2 actual := by
    simpa only [Function.comp_apply, MoleculeData.toyCutOutputReader, freeAtom,
      Equiv.apply_symm_apply] using reads z
  rw [copied, M.section15_current_reader_atom S stateMap wf d reader hReader actual z]
  simp only [actual, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end RawIncidence
end
end Boltzmann.Molecule
