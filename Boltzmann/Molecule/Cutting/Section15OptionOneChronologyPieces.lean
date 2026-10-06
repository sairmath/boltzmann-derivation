module

public import Boltzmann.Molecule.Cutting.Section15OptionOneChronologyWeak
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedStateDegree

/-!
# Option 1: port-form-based original piece transport at every record

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), page 185.
The original pre-state retains untouched exterior atoms. Nested actual-cut
port forms, rather than cardinality agreement, identify every original
piece degree and three shape. Thus earlier recorded atoms have a genuine
positive original piece degree for the weak time-goodness criterion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

theorem section15OptionOneDecodeState_eq_sdiff {M N : RawIncidence} {A : Finset M.Atom}
    (e : N.Atom ≃ M.AtomIn A) (U : Finset N.Atom) :
    section15OptionOneDecodeState e U = Finset.univ \ (A \ section15OptionOneDecodeSet e U) := by
  ext a
  simp only [section15OptionOneDecodeState, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  tauto

theorem ToyUpRun.section15_entry_cut_subset {M : RawIncidence}
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) (inv : M.UpInvariant st) :
    ∀ entry ∈ steps, entry.2 ⊆ entry.1.remaining := by
  induction run with
  | nil => simp
  | @cons st next fin C steps step tail ih =>
    intro entry member
    rcases List.mem_cons.mp member with rfl | later
    · exact toyUpStep_cut_subset step inv
    · exact ih (step.upInvariant inv) entry later

/-- Every atom in a genuine UP cut has positive current piece degree.
Empty control records contribute no atom. -/
theorem ToyUpRun.section15_entry_pieceDegree_pos {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) (inv : M.UpInvariant st) (mono : M.MonoProperty st)
    (entry : UpState M × Finset M.Atom) (recorded : entry ∈ steps)
    (a : M.Atom) (member : a ∈ entry.2) : 0 < M.pieceDegree entry.1.remaining entry.2 a := by
  rcases run.section15_piece_shapes path acyclic allC top bottom noTwo inv mono
    entry recorded ⟨a, member⟩ with two | three | four | pair
  · obtain ⟨n, singleton, degree, _⟩ := two
    have same := Finset.mem_singleton.mp (singleton ▸ member)
    rw [same, degree]
    decide
  · obtain ⟨n, singleton, degree⟩ := three
    have same := Finset.mem_singleton.mp (singleton ▸ member)
    rw [same, degree]
    decide
  · obtain ⟨n, singleton, degree⟩ := four
    have same := Finset.mem_singleton.mp (singleton ▸ member)
    rw [same, degree]
    decide
  · rw [M.pieceDegree_eq_three_of_pieceIsThirtyThree pair.1 a member]
    decide

variable (M : RawIncidence) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
  (A : Finset M.Atom)

set_option quotPrecheck false in
local notation "N" => (M.section15Select2Macro Finset.univ stateMap wf A).incidence
local notation "decoder" => M.section15Select2MacroAtomEquiv Finset.univ stateMap path allC wf A
  (Finset.subset_univ A)

/-- The actual macro atom map and the original decoder recover exactly
the same arbitrary working set; no output selection is supplied. -/
theorem section15OptionOne_macro_decode_map (U : Finset (N).Atom) :
    (M.toyRefinementAtoms A (section15OptionOneDecodeSet decoder U)).map
      (M.section15Select2MacroMap Finset.univ stateMap path allC wf A (Finset.subset_univ A)).atoms.toEmbedding = U := by
  exact (M.section15MaintrSelectedState_selection_map Finset.univ stateMap path allC wf A
    (Finset.subset_univ A) _).trans (M.section15Select2MacroSelection_image_inverse
      Finset.univ stateMap path allC wf A (Finset.subset_univ A) U)

private theorem restored_base (U : Finset (N).Atom) :
    A \ (A \ section15OptionOneDecodeSet decoder U) = section15OptionOneDecodeSet decoder U := by
  have subset := section15OptionOneDecodeSet_subset decoder U
  ext a
  simp only [Finset.mem_sdiff]
  have inside := subset (x := a)
  tauto

/-- Exact piece degree at the same original atom, for every live cut of
the actual macro, follows from the already proved nested port-form law. -/
theorem section15OptionOne_macro_pieceDegree (U C : Finset (N).Atom) (inside : C ⊆ U)
    (a : (N).Atom) (member : a ∈ C) :
    (N).pieceDegree U C a = M.pieceDegree (section15OptionOneDecodeState decoder U)
      (section15OptionOneDecodeSet decoder C) (decoder a).val := by
  let map := M.section15Select2MacroMap Finset.univ stateMap path allC wf A (Finset.subset_univ A)
  let B := A \ section15OptionOneDecodeSet decoder U
  have remaining := restored_base M stateMap path allC wf A U
  have cutSubset : section15OptionOneDecodeSet decoder C ⊆ A \ B := by
    rw [remaining]
    exact Finset.image_subset_image inside
  have mappedState : (M.toyRefinementAtoms A (A \ B)).map map.atoms.toEmbedding = U := by
    rw [remaining]
    exact M.section15OptionOne_macro_decode_map stateMap path allC wf A U
  have mappedCut := M.section15OptionOne_macro_decode_map stateMap path allC wf A C
  obtain ⟨a, rfl⟩ := map.atoms.surjective a
  have original : (M.toyFreeAtomEquiv A a).val ∈ section15OptionOneDecodeSet decoder C := by
    have chosen : (decoder (map.atoms a)).val ∈ section15OptionOneDecodeSet decoder C :=
      Finset.mem_image.mpr ⟨map.atoms a, member, rfl⟩
    simpa only [section15Select2MacroAtomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, map] using chosen
  have degree := toyReline_pieceDegree map.atoms map.ports map.edges
    (M.toyRefinementPiece_isCMolecule allC Finset.univ A)
    (M.section15Select2Macro_isCMolecule Finset.univ stateMap path allC wf A (Finset.subset_univ A))
    map.portAtom map.portSide map.portEdge map.edgeForm
    (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A (section15OptionOneDecodeSet decoder C)) a
  rw [mappedState, mappedCut] at degree
  rw [M.toyRefinementPiece_nested_degree path allC (Finset.subset_univ A)
    (Finset.sdiff_subset) cutSubset a original] at degree
  rw [← section15OptionOneDecodeState_eq_sdiff decoder U] at degree
  simpa only [section15Select2MacroAtomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, map] using degree

/-- The original decoded piece is three exactly when the actual working
macro's recorded piece is three, including every pre-cut state. -/
theorem section15OptionOne_macro_pieceIsThree (U C : Finset (N).Atom) (inside : C ⊆ U) :
    (N).PieceIsThree U C ↔ M.PieceIsThree (section15OptionOneDecodeState decoder U)
      (section15OptionOneDecodeSet decoder C) := by
  let map := M.section15Select2MacroMap Finset.univ stateMap path allC wf A (Finset.subset_univ A)
  let B := A \ section15OptionOneDecodeSet decoder U
  have remaining := restored_base M stateMap path allC wf A U
  have cutSubset : section15OptionOneDecodeSet decoder C ⊆ A \ B := by
    rw [remaining]
    exact Finset.image_subset_image inside
  have mappedState : (M.toyRefinementAtoms A (A \ B)).map map.atoms.toEmbedding = U := by
    rw [remaining]
    exact M.section15OptionOne_macro_decode_map stateMap path allC wf A U
  have mappedCut := M.section15OptionOne_macro_decode_map stateMap path allC wf A C
  have shape := toyReline_pieceIsThree map.atoms map.ports map.edges
    (M.toyRefinementPiece_isCMolecule allC Finset.univ A)
    (M.section15Select2Macro_isCMolecule Finset.univ stateMap path allC wf A (Finset.subset_univ A))
    map.portAtom map.portSide map.portEdge map.edgeForm
    (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A (section15OptionOneDecodeSet decoder C))
  rw [mappedState, mappedCut] at shape
  have nested := M.toyRefinementPiece_nested_three path allC (Finset.subset_univ A)
    (Finset.sdiff_subset (s := A) (t := section15OptionOneDecodeSet decoder U)) cutSubset
  rw [← section15OptionOneDecodeState_eq_sdiff decoder U] at nested
  exact shape.trans nested

/-- In particular every earlier original record supplies a genuinely
nonfixed original port. Positivity is derived from its actual UP shape
and the exact nested port-form transport, not assumed on the prior list. -/
theorem section15OptionOne_macro_records_positive
    (noTwo : (N).NoTwoOvSegments) (noTop : (N).NoCTopFixedEnd)
    {fin : UpState N} {steps : List (UpState N × Finset (N).Atom)}
    (run : (N).ToyUpRun (N).initialUpState steps fin) :
    ∀ entry ∈ section15OptionOneDecodedRecords decoder steps,
      ∀ a ∈ entry.2, 0 < M.pieceDegree entry.1 entry.2 a := by
  intro entry recorded a member
  obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp recorded
  obtain ⟨b, bMember, rfl⟩ := Finset.mem_image.mp member
  have inside := run.section15_entry_cut_subset (N).toyUp_initial_invariant source sourceMember
  have degree := M.section15OptionOne_macro_pieceDegree stateMap path allC wf A
    source.1.remaining source.2 inside b bMember
  rw [← degree]
  let macroWF := M.section15Select2Macro_wellFormed Finset.univ stateMap wf A
  have macroC := M.section15Select2Macro_isCMolecule Finset.univ stateMap path allC wf A
    (Finset.subset_univ A)
  exact run.section15_entry_pieceDegree_pos macroWF.linePathWellFormed macroWF.parentAcyclic
    macroC macroWF.atomsHaveTwoTopPorts macroWF.atomsHaveTwoBottomPorts noTwo
    (N).toyUp_initial_invariant ((N).monoProperty_initialUpState noTop) source sourceMember b bMember

end
end Boltzmann.Molecule.RawIncidence
