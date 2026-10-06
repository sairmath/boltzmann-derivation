module

public import Boltzmann.Molecule.Cutting.Section15StrongFixedPorts
public import Boltzmann.Molecule.Cutting.ToyCutIncidenceMap

/-!
# Exact carrier maps for the strong-pair eligibility test

Source: Definition 12.4's test turns the two chosen free ends fixed.
This file implements that test on the SAME original free-piece carriers
and transports it through an actual cut-incidence map. It is not a
retagging of the input molecule or a claim of integral equivalence after
arbitrary status changes. The current surviving state determines exactly
which of the original free-piece edges have become fixed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M N : RawIncidence}

/-- Fixing selected free edges is functorial for the existing literal
edge embedding, including actual targets with separate empty edges. -/
def ToyCutIncidenceMap.section15FixFreeEnds (map : M.ToyCutIncidenceMap N)
    (ends : Finset M.Edge) :
    (M.section15FixFreeEnds ends).ToyCutIncidenceMap
      (N.section15FixFreeEnds (ends.map map.edges)) where
  atoms := map.atoms
  ports := map.ports
  edges := map.edges
  atomKind := map.atomKind
  portAtom := map.portAtom
  portSide := map.portSide
  portEdge := map.portEdge
  edgeForm edge := by
    change (if map.edges edge ∈ ends.map map.edges ∧ N.edgeForm (map.edges edge) =
        .nonemptyEnd .free then .nonemptyEnd .fixed else N.edgeForm (map.edges edge)) =
      if edge ∈ ends ∧ M.edgeForm edge = .nonemptyEnd .free then
        .nonemptyEnd .fixed else M.edgeForm edge
    simp only [Finset.mem_map, map.edges.injective.eq_iff, exists_eq_right, map.edgeForm]
    rfl

def section15RefinementFixedEdges (M : RawIncidence) (S A : Finset M.Atom) :
    Finset (M.toyFreePiece A).Edge :=
  Finset.univ.filter fun edge => (M.toyRefinementPiece S A).edgeForm edge = .nonemptyEnd .fixed

/-- The current piece is exactly the first free prototype with its
actually broken edges fixed. Original fullness is used explicitly. -/
def section15RefinementFixedMap (M : RawIncidence) (full : M.IsFull)
    (S A : Finset M.Atom) (inside : A ⊆ S) :
    (M.toyRefinementPiece S A).ToyCutIncidenceMap
      ((M.toyFreePiece A).section15FixFreeEnds (M.section15RefinementFixedEdges S A)) where
  atoms := Equiv.refl _
  ports := Equiv.refl _
  edges := Function.Embedding.refl _
  atomKind _ := rfl
  portAtom _ := rfl
  portSide _ := rfl
  portEdge _ := rfl
  edgeForm edge := by
    change (if edge ∈ M.section15RefinementFixedEdges S A ∧
        (M.toyFreePiece A).edgeForm edge = .nonemptyEnd .free then
          .nonemptyEnd .fixed else (M.toyFreePiece A).edgeForm edge) =
      (M.toyRefinementPiece S A).edgeForm edge
    simp only [section15RefinementFixedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases intact : M.SegmentIntact S (M.toyFreeEdgeEquiv A edge).val
    · have notFixed := (M.toyFreePiece A).isFull_iff_no_fixedEnd.mp (M.toyFreePiece_isFull full A) edge
      simp only [ite_eq_left intact, notFixed, false_and, ↓reduceIte]
    · have broken : ¬ M.SegmentIntact A (M.toyFreeEdgeEquiv A edge).val :=
        fun original => intact (original.mono inside)
      have free : (M.toyFreePiece A).edgeForm edge = .nonemptyEnd .free := by
        rw [M.toyFreePiece_edgeForm, ite_eq_right broken]
      simp only [ite_eq_right intact, free, and_self, ↓reduceIte]

/-- Every edge of the actual free-piece prototype has an actual port;
the native cut's extra empty edges are handled by its separate embedding. -/
theorem section15_freePiece_portEdge_surjective (M : RawIncidence) (A : Finset M.Atom) :
    Function.Surjective (M.toyFreePiece A).portEdge := by
  intro edge
  obtain ⟨p, inside, same⟩ := (M.mem_toyFreePieceEdges A _).mp (M.toyFreeEdgeEquiv A edge).property
  let port := (M.toyFreePortEquiv A).symm ⟨p, (M.mem_toyFreePiecePorts A p).mpr inside⟩
  refine ⟨port, M.toyFreeEdge_injective A ?_⟩
  simpa only [M.toyFreePiece_portEdge, port, Equiv.apply_symm_apply] using same

theorem section15RefinementFixedEdges_eq_pair (M : RawIncidence)
    (S A : Finset M.Atom) (p q : (M.toyFreePiece A).Port)
    (fixed : ∀ r : (M.toyFreePiece A).Port,
      (M.toyRefinementPiece S A).edgeForm ((M.toyFreePiece A).portEdge r) = .nonemptyEnd .fixed ↔
        (M.toyFreePiece A).portEdge r = (M.toyFreePiece A).portEdge p ∨
          (M.toyFreePiece A).portEdge r = (M.toyFreePiece A).portEdge q) :
    M.section15RefinementFixedEdges S A =
      {(M.toyFreePiece A).portEdge p, (M.toyFreePiece A).portEdge q} := by
  ext edge
  obtain ⟨r, rfl⟩ := M.section15_freePiece_portEdge_surjective A edge
  simpa only [section15RefinementFixedEdges, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton] using fixed r

end
end Boltzmann.Molecule.RawIncidence
