module

public import Boltzmann.Molecule.Cutting.ToyRefinementPiece

/-!
# Cutting inside an actual freed toy macro

The original macro boundary ports remain free throughout its internal
refinement. A cut of B inside the macro creates fixed ends only at its
remaining internal neighbors. Reading the next free piece C agrees
pointwise with the existing ambient state S\\B used by ordered refinements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Pointwise free-piece evaluation inside the actual realized current-state
macro. Original path incidence supplies the required local endpoint uniqueness. -/
theorem toyRefinementPiece_piece_form (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S A R C : Finset M.Atom) (p : (M.toyRefinementPiece S A).Port)
    (hp : M.portAtom (M.toyFreePortEquiv A p).1 ∈ C) :
    (M.toyRefinementPiece S A).piecePortForm (M.toyRefinementAtoms A R)
        (M.toyRefinementAtoms A C) p =
      if (M.toyRefinementPiece S A).SegmentIntact (M.toyRefinementAtoms A R)
          ((M.toyRefinementPiece S A).portEdge p) then
        (if (M.toyRefinementPiece S A).SegmentIntact (M.toyRefinementAtoms A C)
            ((M.toyRefinementPiece S A).portEdge p) then
          (M.toyRefinementPiece S A).edgeForm ((M.toyRefinementPiece S A).portEdge p)
          else .nonemptyEnd .free)
        else .nonemptyEnd .fixed := by
  let F := M.toyRefinementPiece S A
  by_cases hR : F.SegmentIntact (M.toyRefinementAtoms A R) (F.portEdge p)
  · rw [ite_eq_left hR]
    by_cases hCi : F.SegmentIntact (M.toyRefinementAtoms A C) (F.portEdge p)
    · rw [ite_eq_left hCi, F.piecePortForm_of_inside hR hCi]
    · rw [ite_eq_right hCi]
      apply F.piecePortForm_eq_free hR hCi
      rintro ⟨n, hn, _, hsee⟩
      have hseeM := (M.toyRefinementPiece_seesAtom hC S A p n).mp hsee
      have hi := M.toy_segmentIntact_of_seesAtom hpath hC hp
        ((M.mem_toyRefinementAtoms A C n).mp hn) hseeM
      apply hCi
      apply (M.toyRefinementPiece_intact_iff hC S A C (F.portEdge p)).mpr
      have he : (M.toyFreeEdgeEquiv A (F.portEdge p)).1 =
          M.portEdge (M.toyFreePortEquiv A p).1 := M.toyFreePiece_portEdge A p
      rw [he]
      exact Finset.inter_subset_left.trans hi
  · rw [ite_eq_right hR, F.piecePortForm_of_broken hR,
      F.portForm_of_broken_cAtom hR (M.toyRefinementPiece_isCMolecule hC S A _)]

/-- **Nested free-cut composition, pointwise.** The macro is first cut as
free from S; B is then removed inside that actual macro; C is cut as free
from its remainder. Its original port forms are precisely the forms read
by the ambient ordered-refinement state S\\B. -/
theorem toyRefinementPiece_nested_form (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A B C : Finset M.Atom} (hAS : A ⊆ S) (hBA : B ⊆ A)
    (hCsub : C ⊆ A \ B) (p : (M.toyRefinementPiece S A).Port)
    (hp : M.portAtom (M.toyFreePortEquiv A p).1 ∈ C) :
    (M.toyRefinementPiece S A).piecePortForm (M.toyRefinementAtoms A (A \ B))
        (M.toyRefinementAtoms A C) p =
      M.piecePortForm (S \ B) C (M.toyFreePortEquiv A p).1 := by
  let F := M.toyRefinementPiece S A
  let q := (M.toyFreePortEquiv A p).1
  have hpAB := hCsub hp
  have hpA := (Finset.mem_sdiff.mp hpAB).1
  have hpB := (Finset.mem_sdiff.mp hpAB).2
  have hCA : C ⊆ A := hCsub.trans Finset.sdiff_subset
  have hedge : (M.toyFreeEdgeEquiv A (F.portEdge p)).1 = M.portEdge q :=
    M.toyFreePiece_portEdge A p
  by_cases hAi : M.SegmentIntact A (M.portEdge q)
  · have hSi := hAi.mono hAS
    have hiA : M.segmentAtoms (M.portEdge q) ∩ A = M.segmentAtoms (M.portEdge q) :=
      Finset.inter_eq_left.mpr hAi
    have hfR : F.SegmentIntact (M.toyRefinementAtoms A (A \ B)) (F.portEdge p) ↔
        M.SegmentIntact (S \ B) (M.portEdge q) := by
      rw [M.toyRefinementPiece_intact_iff hC, hedge, hiA]
      constructor
      · intro h
        exact h.trans (Finset.sdiff_subset_sdiff hAS (Finset.Subset.refl _))
      · intro h n hn
        exact Finset.mem_sdiff.mpr ⟨hAi hn, (Finset.mem_sdiff.mp (h hn)).2⟩
    have hfC : F.SegmentIntact (M.toyRefinementAtoms A C) (F.portEdge p) ↔
        M.SegmentIntact C (M.portEdge q) := by
      rw [M.toyRefinementPiece_intact_iff hC, hedge, hiA]
      rfl
    have hfEdge : F.edgeForm (F.portEdge p) = M.edgeForm (M.portEdge q) := by
      rw [M.toyRefinementPiece_initial_form hpath hC,
        M.piecePortForm_of_inside hSi hAi]
    rw [M.toyRefinementPiece_piece_form hpath hC S A (A \ B) C p hp,
      M.toyRefinement_original_piece_form hpath hC hp]
    dsimp only [F, q] at hfR hfC
    rw [propext hfR, propext hfC]
    split_ifs <;> first | exact hfEdge | rfl
  · have hsingle := M.toyRefinement_boundary_segment_inter hpath hC hpA hAi
    have hfR : F.SegmentIntact (M.toyRefinementAtoms A (A \ B)) (F.portEdge p) := by
      rw [M.toyRefinementPiece_intact_iff hC, hedge, hsingle]
      exact Finset.singleton_subset_iff.mpr hpAB
    have hfC : F.SegmentIntact (M.toyRefinementAtoms A C) (F.portEdge p) := by
      rw [M.toyRefinementPiece_intact_iff hC, hedge, hsingle]
      exact Finset.singleton_subset_iff.mpr hp
    have hRiff : M.SegmentIntact (S \ B) (M.portEdge q) ↔ M.SegmentIntact S (M.portEdge q) := by
      constructor
      · exact fun h => h.mono Finset.sdiff_subset
      · intro h n hn
        refine Finset.mem_sdiff.mpr ⟨h hn, ?_⟩
        intro hnB
        have hnA := hBA hnB
        have heq : n = M.portAtom q := by
          exact Finset.mem_singleton.mp (hsingle ▸ Finset.mem_inter.mpr ⟨hn, hnA⟩)
        exact hpB (heq ▸ hnB)
    have hCi : ¬ M.SegmentIntact C (M.portEdge q) := fun h => hAi (h.mono hCA)
    rw [F.piecePortForm_of_inside hfR hfC, M.toyRefinementPiece_initial_form hpath hC,
      M.toyRefinement_original_piece_form hpath hC hpA,
      M.toyRefinement_original_piece_form hpath hC hp]
    dsimp only [q] at hAi hCi hRiff
    rw [propext hRiff, ite_eq_right hAi, ite_eq_right hCi]

end Boltzmann.Molecule.RawIncidence
