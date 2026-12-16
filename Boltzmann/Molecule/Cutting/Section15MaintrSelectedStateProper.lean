module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedStateDegree

/-!
# Section 15: working-macro properness on the original current carrier

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), page 184.
The literal bond-graph isomorphism and exact current-state degrees transport
Definition 11.3 from the SELECT2 working macro to its original surviving
base. This is a transport theorem; it does not assume that MAINTR already
has a proper final or initial state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem atomMultigraph_adjacent_iff (N : RawIncidence)
    (orientation : N.BondOrientationWellFormed) (a b : N.Atom) :
    (N.atomBondMultigraph orientation).Adjacent a b ↔ N.BondAdjacent a b := by
  change (∃ e, Sym2.mk (orientation.parentAtom e) (orientation.childAtom e) = Sym2.mk a b) ↔ _
  simp only [Sym2.eq_iff, BondAdjacent, orientation.parent_iff_exists_bondEdge]
  rw [exists_or]
  simp only [eq_comm]

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
  (A : Finset M.Atom) (hAS : A ⊆ S) (orientation : M.BondOrientationWellFormed)

include orientation in
/-- Actual working-macro adjacency is exactly original adjacency of the
same decoded atoms; the underlying isomorphism retains original bonds. -/
theorem section15MaintrSelectedState_adjacent
    (a b : (M.section15Select2Macro S stateMap wf A).incidence.Atom) :
    (M.section15Select2Macro S stateMap wf A).incidence.BondAdjacent a b ↔
      M.BondAdjacent
        (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS a).val
        (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS b).val := by
  let iso := M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS orientation
  have adjacent := iso.adjacent_iff a b
  rw [M.inducedBondMultigraph_adjacent_iff,
    atomMultigraph_adjacent_iff] at adjacent
  exact adjacent.symm

/-- Every original remaining base atom has its unique actual macro atom. -/
theorem section15MaintrSelectedState_lift (B : Finset M.Atom)
    {a : M.Atom} (member : a ∈ A \ B) :
    ∃ n : (M.section15Select2Macro S stateMap wf A).incidence.Atom,
      n ∈ Finset.univ \ M.section15Select2MacroSelection S stateMap path allC wf A hAS B ∧
      (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).val = a := by
  let decoder := M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS
  let n := decoder.symm ⟨a, (Finset.mem_sdiff.mp member).1⟩
  have same : (decoder n).val = a := congrArg Subtype.val (decoder.apply_symm_apply _)
  refine ⟨n, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, same⟩
  rw [M.mem_section15Select2MacroSelection]
  change (decoder n).val ∉ B
  rw [same]
  exact (Finset.mem_sdiff.mp member).2

include orientation in
/-- Properness uses the whole outer surviving carrier `S \\ B`, not the
fixed-boundary degree of the base alone. -/
theorem section15MaintrSelectedState_proper (B : Finset M.Atom) (hBA : B ⊆ A)
    (proper : (M.section15Select2Macro S stateMap wf A).incidence.ToyProper
      (Finset.univ \ M.section15Select2MacroSelection S stateMap path allC wf A hAS B)
      (Finset.univ \ M.section15Select2MacroSelection S stateMap path allC wf A hAS B)) :
    M.ToyProper (S \ B) (A \ B) := by
  have lift {a : M.Atom} (ha : a ∈ A \ B) :=
    M.section15MaintrSelectedState_lift S stateMap path allC wf A hAS B ha
  have degrees := M.section15MaintrSelectedState_degree S stateMap path allC wf A hAS B hBA
  have adjacent := M.section15MaintrSelectedState_adjacent S stateMap path allC wf A hAS orientation
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨n, member, same⟩ := lift ha
    have result := proper.1 n member
    rwa [degrees n member, same] at result
  · intro a ha b hb edge bothThree
    obtain ⟨n, member, same⟩ := lift ha
    obtain ⟨m, other, same'⟩ := lift hb
    have joined := (adjacent n m).mpr (by simpa only [same, same'] using edge)
    apply proper.2.1 n member m other joined
    simpa only [degrees n member, degrees m other, same, same'] using bothThree
  · intro a ha b hb c hc distinct left right shape
    obtain ⟨n, member, same⟩ := lift ha
    obtain ⟨m, middle, same'⟩ := lift hb
    obtain ⟨r, last, same''⟩ := lift hc
    have different : n ≠ r := by
      intro equal
      apply distinct
      simpa only [same, same''] using congrArg
        (fun n => (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).val) equal
    apply proper.2.2 n member m middle r last different
      ((adjacent n m).mpr (by simpa only [same, same'] using left))
      ((adjacent r m).mpr (by simpa only [same'', same'] using right))
    simpa only [degrees n member, degrees m middle, degrees r last, same, same', same''] using shape

/-- Actual SELECT2 survivors in the working macro have degree three or
four. The conclusion is obtained from the constructed saturated run. -/
theorem section15MaintrSelectedState_macro_degrees
    (currentNoTwo : data.incidence.NoTwoOvSegments) (Y : Finset M.Atom)
    (noBottom : ∀ p : M.Port, M.portAtom p ∈ A → M.portSide p = .bottom →
      M.piecePortForm S A p ≠ .nonemptyEnd .fixed)
    (noDegreeTwo : ∀ n ∈ A, M.pieceDegree S A n ≠ 2)
    {n : (M.section15Select2Macro S stateMap wf A).incidence.Atom}
    (member : n ∈ Finset.univ \ M.section15Select2MacroOutput S stateMap path allC wf A hAS Y) :
    (M.section15Select2Macro S stateMap wf A).incidence.degreeIn
        (Finset.univ \ M.section15Select2MacroOutput S stateMap path allC wf A hAS Y) n = 3 ∨
      (M.section15Select2Macro S stateMap wf A).incidence.degreeIn
        (Finset.univ \ M.section15Select2MacroOutput S stateMap path allC wf A hAS Y) n = 4 := by
  let N := (M.section15Select2Macro S stateMap wf A).incidence
  let macroWF := M.section15Select2Macro_wellFormed S stateMap wf A
  let macroOrientation := M.section15Select2MacroOrientation S stateMap wf A
  let seed := N.section15DegreeThreeAtoms Finset.univ
  let marked := M.section15Select2MacroSelection S stateMap path allC wf A hAS Y
  have spec := N.section15Select2Execution_spec macroOrientation Finset.univ marked seed
    (Finset.subset_univ _) (Finset.filter_subset _ _)
  apply N.section15Select2Terminal_degree_three_or_four macroOrientation
    macroWF.linePathWellFormed macroWF.parentAcyclic
    (M.section15Select2Macro_isCMolecule S stateMap path allC wf A hAS)
    macroWF.atomsHaveTwoTopPorts macroWF.atomsHaveTwoBottomPorts
    (M.section15Select2Macro_noTwoOvSegments S stateMap allC wf A currentNoTwo)
    Finset.univ _ spec.2.1 spec.2.2.2.1
    (M.section15Select2Macro_noBottom S stateMap path allC wf A hAS noBottom)
    (fun n _ => ?_) (fun n hn => spec.2.2.1 (Finset.mem_union_left _ hn)) member
  rw [M.section15Select2Macro_degree S stateMap path allC wf A hAS]
  exact noDegreeTwo _ (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).property

/-- The actual chosen SELECT2 output has properness and degrees on the
outer current carrier, together with the original literal bond forest. -/
theorem section15MaintrSelectedState_output
    (currentNoTwo : data.incidence.NoTwoOvSegments) (Y : Finset M.Atom)
    (noBottom : ∀ p : M.Port, M.portAtom p ∈ A → M.portSide p = .bottom →
      M.piecePortForm S A p ≠ .nonemptyEnd .fixed)
    (noDegreeTwo : ∀ n ∈ A, M.pieceDegree S A n ≠ 2)
    (forestAfterY : (M.inducedBondMultigraph orientation (A \ Y)).IsForest) :
    let B := M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y
    M.ToyProper (S \ B) (A \ B) ∧
      (∀ n ∈ A \ B, M.degreeIn (S \ B) n = 3 ∨ M.degreeIn (S \ B) n = 4) ∧
      (M.inducedBondMultigraph orientation (A \ B)).IsForest := by
  let B := M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y
  have selection : M.section15Select2MacroSelection S stateMap path allC wf A hAS B =
      M.section15Select2MacroOutput S stateMap path allC wf A hAS Y :=
    M.section15Select2MacroSelection_image_inverse S stateMap path allC wf A hAS _
  have result := M.section15Select2MacroOutput_proper_originalForest
    S stateMap path allC wf A hAS orientation currentNoTwo Y noBottom noDegreeTwo forestAfterY
  have subset := M.section15Select2MacroOriginalOutput_subset S stateMap path allC wf A hAS Y
  refine ⟨M.section15MaintrSelectedState_proper S stateMap path allC wf A hAS orientation
    B subset (by rw [selection]; exact result.1), ?_, result.2⟩
  intro a member
  obtain ⟨n, retained, same⟩ :=
    M.section15MaintrSelectedState_lift S stateMap path allC wf A hAS B member
  have degree := M.section15MaintrSelectedState_degree S stateMap path allC wf A hAS B subset n retained
  rw [selection] at retained degree
  have threeFour := M.section15MaintrSelectedState_macro_degrees S stateMap path allC wf A hAS
    currentNoTwo Y noBottom noDegreeTwo retained
  rwa [degree, same] at threeFour

end
end Boltzmann.Molecule.RawIncidence
