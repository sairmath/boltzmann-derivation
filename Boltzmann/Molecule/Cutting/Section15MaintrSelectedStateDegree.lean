module

public import Boltzmann.Molecule.Cutting.Section15Select2MacroConclusion

/-!
# Section 15: exact post-SELECT2 degrees in the outer current state

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), page 184.
The working free macro is not an extra physical cut. Its remaining degree
after selecting original atoms `B` is the degree in the actual outer state
`S \\ B`. The proof uses the existing portwise nested-cut identity and the
constructed incidence map, retaining inherited free and fixed boundaries.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
  (A : Finset M.Atom) (hAS : A ⊆ S)

/-- Selecting original atoms agrees with the actual prototype-to-macro
atom equivalence, not merely with a cardinality comparison. -/
theorem section15MaintrSelectedState_selection_map (B : Finset M.Atom) :
    (M.toyRefinementAtoms A B).map
      (M.section15Select2MacroMap S stateMap path allC wf A hAS).atoms.toEmbedding =
        M.section15Select2MacroSelection S stateMap path allC wf A hAS B := by
  let map := M.section15Select2MacroMap S stateMap path allC wf A hAS
  ext n
  obtain ⟨n, rfl⟩ := map.atoms.surjective n
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply,
    mem_section15Select2MacroSelection,
    section15Select2MacroAtomEquiv, Equiv.trans_apply, map]
  exact M.mem_toyRefinementAtoms A B n

/-- Pointwise post-selection degrees agree on the actual current outer
carrier; atoms outside the working macro remain in `S \\ B`. -/
theorem section15MaintrSelectedState_degree (B : Finset M.Atom) (hBA : B ⊆ A)
    (n : (M.section15Select2Macro S stateMap wf A).incidence.Atom)
    (member : n ∈ Finset.univ \
      M.section15Select2MacroSelection S stateMap path allC wf A hAS B) :
    (M.section15Select2Macro S stateMap wf A).incidence.degreeIn
      (Finset.univ \ M.section15Select2MacroSelection S stateMap path allC wf A hAS B) n =
        M.degreeIn (S \ B)
          (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).val := by
  let map := M.section15Select2MacroMap S stateMap path allC wf A hAS
  let N := (M.section15Select2Macro S stateMap wf A).incidence
  let macroWF := M.section15Select2Macro_wellFormed S stateMap wf A
  have macroC := M.section15Select2Macro_isCMolecule S stateMap path allC wf A hAS
  obtain ⟨n, rfl⟩ := map.atoms.surjective n
  have original : (M.toyFreeAtomEquiv A n).val ∈ A \ B := by
    refine Finset.mem_sdiff.mpr ⟨(M.toyFreeAtomEquiv A n).property, ?_⟩
    have notSelected := (Finset.mem_sdiff.mp member).2
    simpa only [mem_section15Select2MacroSelection, section15Select2MacroAtomEquiv,
      Equiv.trans_apply, Equiv.symm_apply_apply, map] using notSelected
  have mapped := M.section15MaintrSelectedState_selection_map S stateMap path allC wf A hAS (A \ B)
  rw [M.section15Select2MacroSelection_complement] at mapped
  have degree := toyReline_pieceDegree map.atoms map.ports map.edges
    (M.toyRefinementPiece_isCMolecule allC S A) macroC
    map.portAtom map.portSide map.portEdge map.edgeForm
    (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A (A \ B)) n
  rw [mapped] at degree
  rw [N.pieceDegree_eq_degreeIn macroWF.linePathWellFormed
    (N.isRegular_of_isCMolecule macroC) member] at degree
  rw [M.toyRefinementPiece_nested_degree path allC hAS hBA
    (Finset.Subset.refl (A \ B)) n original,
    M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) original] at degree
  simpa only [section15Select2MacroAtomEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, map] using degree

end
end Boltzmann.Molecule.RawIncidence
