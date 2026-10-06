module

public import Boltzmann.Molecule.Cutting.ToyFreePieceTraversal

/-!
# The full line-path certificate of a lower-closed free toy piece

Each nonempty line is the actual lower prefix of its original traversal.
The proof uses the original identity maps for coverage and nodup, including
the precise free endpoint at a crossing bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

theorem toyFreePiece_linePath (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom} (hclosed : M.ToyNoBottom A) :
    (M.toyFreePiece A).LinePathWellFormed := by
  apply (M.toyFreePiece A).linePathWellFormed_of_traversalAlternatives
    (M.toyFreePiece_bondOrientation hC hpath.bondOrientation A)
    (M.toyFreePiece_nonemptyEndArity hpath hC A)
    (M.toyFreePiece_emptyEndArity hpath A)
  intro line
  let l := (M.toyFreeLineEquiv A line).1
  obtain ⟨e, heA, hel⟩ := (M.mem_toyFreePieceLines A _).mp
    (M.toyFreeLineEquiv A line).2
  obtain ⟨p, hpA, hpe⟩ := (M.mem_toyFreePieceEdges A e).mp heA
  have hpl : M.lineOfEdge (M.portEdge p) = l := by
    simpa only [hpe] using hel
  have hbot : M.edgeForm (hpath.lineEnds.bottomEndOf l).1 ≠ .emptyEnd := by
    intro h
    have hmem := (M.mem_edgesOfLine l (M.portEdge p)).mpr hpl
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd l h, Finset.mem_singleton] at hmem
    have hp := (M.mem_portsOfEdge _ p).mpr hmem
    rw [M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity h] at hp
    exact Finset.notMem_empty p hp
  obtain ⟨_, start, walk, hedges, hatoms, hcoverage⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd l hbot
  have hpwalk : M.portAtom p ∈ walk.atoms := by
    apply List.mem_toFinset.mp
    apply M.atomsOnLine_subset_traversal_atoms hpath l walk hcoverage
    exact (M.mem_atomsOnLine l _).mpr ⟨p, rfl, hpl⟩
  have hstartA : start ∈ A := walk.toy_mem_start_of_mem_lowerClosed hclosed hpwalk hpA
  let ai := (M.toyFreeAtomEquiv A).symm ⟨start, hstartA⟩
  have hai : (M.toyFreeAtomEquiv A ai).1 = start :=
    congrArg Subtype.val ((M.toyFreeAtomEquiv A).apply_symm_apply _)
  obtain ⟨pb, hpbstart, hpbside, hpbedge⟩ := walk.exists_bottom_port
  have hbA : (hpath.lineEnds.bottomEndOf l).1 ∈ M.toyFreePieceEdges A :=
    (M.mem_toyFreePieceEdges A _).mpr ⟨pb, hpbstart ▸ hstartA, hpbedge⟩
  let ei := (M.toyFreeEdgeEquiv A).symm ⟨(hpath.lineEnds.bottomEndOf l).1, hbA⟩
  have hei : (M.toyFreeEdgeEquiv A ei).1 = (hpath.lineEnds.bottomEndOf l).1 :=
    congrArg Subtype.val ((M.toyFreeEdgeEquiv A).apply_symm_apply _)
  obtain ⟨ti, wi, hesub, hasub, hti, hcover⟩ :=
    M.toyFreePiece_traversal hpath hC hclosed walk
      (hpath.lineEnds.topEndOf l).2 ei ai hei hai
  apply Or.inr
  refine ⟨ei, ti, ai, wi, ?_, hti, M.toyFreePiece_no_emptyEnd hpath A ei,
    M.toyFreePiece_no_emptyEnd hpath A ti, ?_, ?_, ?_⟩
  · have hinc : (M.toyFreePiece A).EdgeAtAtomOnSide ai .bottom ei := by
      apply (M.toyFreePiece_edgeAtAtomOnSide A _ _ _).mpr
      rw [hai, hei]
      exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pb, hpbstart, hpbside, hpbedge⟩
    apply M.toyFreePiece_end_of_incidence A ei ai .bottom hinc
    apply M.toyFreePiece_not_bond A ei
    rw [hei]
    have he := ((M.isBottomEnd_iff _).mp (hpath.lineEnds.bottomEndOf l).2).1
    rw [M.mem_endEdges] at he
    rcases he with he | he | he <;> rw [he] <;> exact EdgeForm.noConfusion
  · exact (hesub.nodup hedges).of_map _
  · exact (hasub.nodup hatoms).of_map _
  · ext f
    rw [List.mem_toFinset, ← hcover, ← List.mem_toFinset, hcoverage,
      M.mem_edgesOfLine, (M.toyFreePiece A).mem_edgesOfLine]
    change M.lineOfEdge (M.toyFreeEdgeEquiv A f).1 =
        (M.toyFreeLineEquiv A line).1 ↔ _
    rw [← M.toyFreePiece_lineOfEdge]
    exact (M.toyFreeLine_injective A).eq_iff

end Boltzmann.Molecule.RawIncidence
