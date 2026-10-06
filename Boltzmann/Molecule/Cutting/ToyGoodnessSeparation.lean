module

public import Boltzmann.Molecule.Cutting.ToyGoodness
public import Boltzmann.Molecule.LineTraversalBoundaryEnds

/-!
# Original-coordinate separation suffices for toy goodness

Uniform separation is imposed directly on the original atom-time and
edge-velocity readers over a supplied nonempty support. The fixed ends of
33A and the distinct same-atom ends of 33B are then derived from actual
piece geometry. No output-goodness premise, empty-support construction,
physical trajectory, or physical support realization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- A highest atom's top ports become actual ends when its carrier is cut
as free. Every port and edge remains the original incidence identity. -/
theorem toy_highest_top_piece_end (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} {a : M.Atom} (hhigh : M.IsHighestIn A a)
    {p : M.Port} (hp : M.portAtom p = a) (hside : M.portSide p = .top) :
    ∃ status, M.piecePortForm S A p = .nonemptyEnd status := by
  classical
  have hinc : M.EdgeAtAtomOnSide a .top (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hp, hside, rfl⟩
  have hnoSees : ∀ b ∈ A, ¬ M.SeesAtom p b := by
    intro b hb hsees
    have hparent := (M.toy_ovParent_iff_parent hpath hC).mp
      (M.ovParent_of_seesAtom_top hside hsees)
    rw [hp] at hparent
    exact hhigh.2 b hb (Relation.TransGen.single hparent)
  by_cases hS : M.SegmentIntact S (M.portEdge p)
  · by_cases hA : M.SegmentIntact A (M.portEdge p)
    · rw [M.piecePortForm_of_inside hS hA]
      cases hf : M.edgeForm (M.portEdge p) with
      | nonemptyEnd status => exact ⟨status, rfl⟩
      | emptyEnd =>
          exact False.elim
            (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide hpath.emptyEndArity hinc hf)
      | bond =>
          let edge : M.BondEdge := ⟨M.portEdge p, hf⟩
          have he := hpath.bondOrientation.parentVia_endpoints edge
          have hparentA : hpath.bondOrientation.parentAtom edge ∈ A := by
            obtain ⟨q, hq, _, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp he.2.1
            apply hA
            apply (M.mem_segmentAtoms _ _).mpr
            exact ⟨q, hq, hqe ▸ M.sameMaximalOvSegment_refl _⟩
          exact False.elim (hnoSees _ hparentA
            (Or.inr ⟨hside, M.portEdge p, he.2.1, Relation.ReflTransGen.refl⟩))
    · exact ⟨.free, M.piecePortForm_eq_free hS hA (by
        rintro ⟨b, hb, _, hsees⟩
        exact hnoSees b hb hsees)⟩
  · exact ⟨.fixed, (M.piecePortForm_of_broken hS).trans
      (M.portForm_of_broken_cAtom hS (hC _))⟩

/-- Every nonempty toy carrier has two actual distinct end edges at one
atom after the free cut. A highest atom supplies its two top ports, whose
edge identities are distinct by the original same-side incidence law. -/
theorem toy_piece_has_distinct_end_edges (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    {S A : Finset M.Atom} (hne : A.Nonempty) :
    ∃ a ∈ A, ∃ p q : M.Port,
      M.portAtom p = a ∧ M.portAtom q = a ∧ M.portEdge p ≠ M.portEdge q ∧
      (∃ status, M.piecePortForm S A p = .nonemptyEnd status) ∧
      (∃ status, M.piecePortForm S A q = .nonemptyEnd status) := by
  classical
  obtain ⟨a, hhigh⟩ := M.exists_isHighestIn hacyclic hne
  obtain ⟨p, q, hpq, hports⟩ := Finset.card_eq_two.mp (M.card_topPortsAt htop a)
  have hp : p ∈ M.topPortsAt a := by rw [hports]; simp
  have hq : q ∈ M.topPortsAt a := by rw [hports]; simp
  have hp' := (M.mem_topPortsAt a p).mp hp
  have hq' := (M.mem_topPortsAt a q).mp hq
  refine ⟨a, hhigh.1, p, q, hp'.1, hq'.1, ?_,
    M.toy_highest_top_piece_end hpath hC hhigh hp'.1 hp'.2,
    M.toy_highest_top_piece_end hpath hC hhigh hq'.1 hq'.2⟩
  intro heq
  exact hpq (hpath.eq_port_of_same_edge_on_side heq hp'.2 hq'.2)

/-- Degree three supplies its actual fixed end inside the cut piece. -/
theorem toy_fixed_piece_port_of_degree_three (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {a : M.Atom} (hdegree : M.pieceDegree S A a = 3) :
    ∃ p, p ∈ M.fixedPiecePortsAt S A a := by
  have hcard := M.pieceDegree_add_card_fixedPiecePortsAt htop hbottom S A a
  have hpos : 0 < (M.fixedPiecePortsAt S A a).card := by omega
  exact Finset.card_pos.mp hpos

/-- Uniform separation of distinct original atom times gives 33A goodness
using the time alternative of (9.47) and the actual two fixed ends. -/
theorem toy_goodThirtyThreeA_of_time_separation (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (htime : ∀ m n : M.Atom, m ≠ n → ∀ z ∈ support,
      initialLinkFarFactor d epsilon ≤ |z.2 m - z.2 n|)
    {S A : Finset M.Atom} (hshape : M.PieceIsThirtyThreeA S A) :
    M.ToyGoodThirtyThreeA layers d epsilon support S A := by
  obtain ⟨m, n, hmn, hA, _, hm, hn⟩ := hshape.1
  obtain ⟨p, hp⟩ := M.toy_fixed_piece_port_of_degree_three htop hbottom hm
  obtain ⟨q, hq⟩ := M.toy_fixed_piece_port_of_degree_three htop hbottom hn
  exact ⟨hshape, m, n, hmn, hA, p, q, hp, hq,
    Or.inr (Or.inr (Or.inl (htime m n hmn)))⟩

/-- Uniform separation on distinct original atom times and edge velocities
gives 33B goodness with actual same-atom end witnesses. -/
theorem toy_goodThirtyThreeB_of_separation (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (htime : ∀ m n : M.Atom, m ≠ n → ∀ z ∈ support,
      initialLinkFarFactor d epsilon ≤ |z.2 m - z.2 n|)
    (hvelocity : ∀ e f : M.Edge, e ≠ f → ∀ z ∈ support,
      initialLinkFarFactor d epsilon ≤ dist (z.1 e).2 (z.1 f).2)
    {S A : Finset M.Atom} (hshape : M.PieceIsThirtyThreeB S A) :
    M.ToyGoodThirtyThreeB d epsilon support S A := by
  obtain ⟨m, n, hmn, hA, _, _, _⟩ := hshape.1
  have hne : A.Nonempty := by rw [hA]; exact ⟨m, by simp⟩
  obtain ⟨a, ha, p, q, hp, hq, hpq, hpe, hqe⟩ :=
    M.toy_piece_has_distinct_end_edges hpath hC hacyclic htop (S := S) hne
  exact ⟨hshape, m, n, hmn, hA, hC m, hC n, a, ha, p, q, hp, hq, hpq,
    hpe, hqe, hvelocity _ _ hpq, htime m n hmn⟩

/-- Checkable separation of the original readers on a supplied nonempty
support implies the all-33-good simplification. The hypothesis quantifies
only over original atom/edge identities, not cuts, outputs, or good counts.
No realization of the supplied support by physical trajectories is claimed. -/
theorem toy_allThirtyThreeGood_of_separation (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hsupport : support.Nonempty)
    (htime : ∀ m n : M.Atom, m ≠ n → ∀ z ∈ support,
      initialLinkFarFactor d epsilon ≤ |z.2 m - z.2 n|)
    (hvelocity : ∀ e f : M.Edge, e ≠ f → ∀ z ∈ support,
      initialLinkFarFactor d epsilon ≤ dist (z.1 e).2 (z.1 f).2) :
    support.Nonempty ∧ M.ToyAllThirtyThreeGood layers d epsilon support := by
  refine ⟨hsupport, ?_⟩
  intro S A _ hshape
  by_cases hA : M.PieceIsThirtyThreeA S A
  · exact Or.inl (M.toy_goodThirtyThreeA_of_time_separation htop hbottom layers d epsilon support htime hA)
  · exact Or.inr (M.toy_goodThirtyThreeB_of_separation hpath hC hacyclic htop d epsilon support
      htime hvelocity ⟨hshape, hA⟩)

end
end Boltzmann.Molecule.RawIncidence
