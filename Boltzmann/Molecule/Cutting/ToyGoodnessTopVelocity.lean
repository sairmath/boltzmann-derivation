module

public import Boltzmann.Molecule.Cutting.ToyGoodnessNeighborhood

/-!
# Goodness from actual outgoing velocity pairs

The highest atom in a nonempty cut carrier supplies two distinct original
top ports. The existing free-cut geometry makes both of their edges actual
ends of the piece. Thus (9.48) needs uniform velocity separation only for
each atom's two outgoing edges, together with distinct atom-time separation.
No separation of unrelated original edge velocities is required.

All end and atom witnesses are fixed before quantifying over support.
Strict versions at one supplied reader give an open neighborhood using
only the finite original time pairs and same-atom top-port pairs. This is
an open set of readers, with no assertion of collision compatibility or
existence of physical support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- A highest atom supplies distinct actual end edges with their original
top-port memberships retained, for every nonempty free-cut carrier. -/
theorem toy_piece_has_distinct_top_end_edges (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    {S A : Finset M.Atom} (hne : A.Nonempty) :
    ∃ a ∈ A, ∃ p ∈ M.topPortsAt a, ∃ q ∈ M.topPortsAt a,
      M.portEdge p ≠ M.portEdge q ∧
      (∃ status, M.piecePortForm S A p = .nonemptyEnd status) ∧
      (∃ status, M.piecePortForm S A q = .nonemptyEnd status) := by
  classical
  obtain ⟨a, hhigh⟩ := M.exists_isHighestIn hacyclic hne
  obtain ⟨p, q, hpq, hports⟩ := Finset.card_eq_two.mp (M.card_topPortsAt htop a)
  have hp : p ∈ M.topPortsAt a := by rw [hports]; simp
  have hq : q ∈ M.topPortsAt a := by rw [hports]; simp
  have hp' := (M.mem_topPortsAt a p).mp hp
  have hq' := (M.mem_topPortsAt a q).mp hq
  refine ⟨a, hhigh.1, p, hp, q, hq, ?_,
    M.toy_highest_top_piece_end hpath hC hhigh hp'.1 hp'.2,
    M.toy_highest_top_piece_end hpath hC hhigh hq'.1 hq'.2⟩
  intro heq
  exact hpq (hpath.eq_port_of_same_edge_on_side heq hp'.2 hq'.2)

/-- Definition 9.4(3c) follows from the uniform time gaps and only the
actual same-atom outgoing velocity gaps, using fixed original end ports. -/
theorem toy_goodThirtyThreeB_of_top_velocity_separation (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (htime : ∀ m n : M.Atom, m ≠ n → ∀ z ∈ support,
      initialLinkFarFactor d epsilon ≤ |z.2 m - z.2 n|)
    (hvelocity : ∀ a : M.Atom, ∀ p ∈ M.topPortsAt a, ∀ q ∈ M.topPortsAt a,
      M.portEdge p ≠ M.portEdge q → ∀ z ∈ support,
        initialLinkFarFactor d epsilon ≤
          dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2)
    {S A : Finset M.Atom} (hshape : M.PieceIsThirtyThreeB S A) :
    M.ToyGoodThirtyThreeB d epsilon support S A := by
  obtain ⟨m, n, hmn, hA, _, _, _⟩ := hshape.1
  have hne : A.Nonempty := by rw [hA]; exact ⟨m, by simp⟩
  obtain ⟨a, ha, p, hp, q, hq, hpq, hpe, hqe⟩ :=
    M.toy_piece_has_distinct_top_end_edges hpath hC hacyclic htop (S := S) hne
  exact ⟨hshape, m, n, hmn, hA, hC m, hC n, a, ha, p, q,
    ((M.mem_topPortsAt a p).mp hp).1, ((M.mem_topPortsAt a q).mp hq).1,
    hpq, hpe, hqe, hvelocity a p hp q hq hpq, htime m n hmn⟩

/-- A supplied nonempty reader support satisfies the all-`{33}` goodness
simplification under time separation and only same-atom top-edge separation.
The predicate and every free-cut carrier are the existing ones. -/
theorem toy_allThirtyThreeGood_of_top_velocity_separation (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hsupport : support.Nonempty)
    (htime : ∀ m n : M.Atom, m ≠ n → ∀ z ∈ support,
      initialLinkFarFactor d epsilon ≤ |z.2 m - z.2 n|)
    (hvelocity : ∀ a : M.Atom, ∀ p ∈ M.topPortsAt a, ∀ q ∈ M.topPortsAt a,
      M.portEdge p ≠ M.portEdge q → ∀ z ∈ support,
        initialLinkFarFactor d epsilon ≤
          dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2) :
    support.Nonempty ∧ M.ToyAllThirtyThreeGood layers d epsilon support := by
  refine ⟨hsupport, ?_⟩
  intro S A _ hshape
  by_cases hA : M.PieceIsThirtyThreeA S A
  · exact Or.inl (M.toy_goodThirtyThreeA_of_time_separation
      htop hbottom layers d epsilon support htime hA)
  · exact Or.inr (M.toy_goodThirtyThreeB_of_top_velocity_separation
      hpath hC hacyclic htop d epsilon support htime hvelocity ⟨hshape, hA⟩)

/-- Strict gaps at one reader extend to an open all-good neighborhood.
Its velocity constraints range only over the actual two top ports at each
atom; no inequalities on unrelated edges are added. -/
theorem toy_exists_open_good_neighborhood_of_top_velocity (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (htime : ∀ m n : M.Atom, m ≠ n →
      initialLinkFarFactor d epsilon < |reader.2 m - reader.2 n|)
    (hvelocity : ∀ a : M.Atom, ∀ p ∈ M.topPortsAt a, ∀ q ∈ M.topPortsAt a,
      M.portEdge p ≠ M.portEdge q →
        initialLinkFarFactor d epsilon <
          dist (reader.1 (M.portEdge p)).2 (reader.1 (M.portEdge q)).2) :
    ∃ U : Set (Definition73AllEdgeRealAssociatedVariables d M),
      IsOpen U ∧ reader ∈ U ∧ M.ToyAllThirtyThreeGood layers d epsilon U := by
  let U : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {z | (∀ m n : M.Atom, m ≠ n →
      initialLinkFarFactor d epsilon < |z.2 m - z.2 n|) ∧
      (∀ a : M.Atom, ∀ p ∈ M.topPortsAt a, ∀ q ∈ M.topPortsAt a,
        M.portEdge p ≠ M.portEdge q →
          initialLinkFarFactor d epsilon <
            dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2)}
  have hopen : IsOpen U := by
    dsimp only [U]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    apply IsOpen.inter
    · repeat' (apply isOpen_iInter_of_finite; intro)
      apply isOpen_lt continuous_const
      fun_prop
    · repeat' (apply isOpen_iInter_of_finite; intro)
      apply isOpen_lt continuous_const
      fun_prop
  have hmem : reader ∈ U := ⟨htime, hvelocity⟩
  refine ⟨U, hopen, hmem, ?_⟩
  exact (M.toy_allThirtyThreeGood_of_top_velocity_separation
    hpath hC hacyclic htop hbottom layers d epsilon U ⟨reader, hmem⟩
    (fun m n hmn z hz => (hz.1 m n hmn).le)
    (fun a p hp q hq hpq z hz => (hz.2 a p hp q hq hpq).le)).2

end
end Boltzmann.Molecule.RawIncidence
