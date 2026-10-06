module

public import Boltzmann.Molecule.Cutting.ToyRegionSigma

/-!
# Section 11: the exact localized sigma value for the selected tree

The original internal bonds are mapped to the actual induced graph edges.
`NoTwoOvSegments` proves injectivity before the tree cardinal identity is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The endpoint map for original bonds internal to an induced atom carrier. -/
noncomputable def toyBondGraphEdgeWithin (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) (e : M.BondIn orientation A) : (M.bondSimpleGraph A).edgeSet := by
  have he := (M.mem_bondsWithin orientation A e.1).mp e.2
  let p : M.AtomIn A := ⟨orientation.parentAtom e.1, he.1⟩
  let c : M.AtomIn A := ⟨orientation.childAtom e.1, he.2⟩
  refine ⟨s(p, c), (SimpleGraph.mem_edgeSet _).mpr ((M.bondSimpleGraph_adj _ p c).mpr ?_)⟩
  refine ⟨?_, Or.inl ⟨e.1.1, orientation.parentVia_endpoints e.1⟩⟩
  intro hpc
  have hpceq : orientation.parentAtom e.1 = orientation.childAtom e.1 := congrArg Subtype.val hpc
  exact hacyclic _ (Relation.TransGen.single
    (show M.Parent (orientation.parentAtom e.1) (orientation.parentAtom e.1) from
      ⟨e.1.1, hpceq.symm ▸ orientation.parentVia_endpoints e.1⟩))

/-- Injection follows from the already-proved global original-bond map,
by sending the actual induced endpoint pair into the whole carrier. -/
theorem toyBondGraphEdgeWithin_injective (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments) (A : Finset M.Atom) :
    Function.Injective (M.toyBondGraphEdgeWithin orientation hacyclic A) := by
  intro e f hef
  apply Subtype.ext
  apply M.toyBondGraphEdge_injective orientation hacyclic hC h104
  apply Subtype.ext
  have heq := congrArg Subtype.val hef
  have hmap := congrArg (Sym2.map (fun a : M.AtomIn A =>
    (⟨a.1, Finset.mem_univ _⟩ : M.AtomIn Finset.univ))) heq
  exact hmap

/-- Every induced graph edge has an original internal bond witness. -/
theorem toyBondGraphEdgeWithin_surjective (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) :
    Function.Surjective (M.toyBondGraphEdgeWithin orientation hacyclic A) := by
  rintro ⟨pair, hpair⟩
  induction pair using Sym2.inductionOn with
  | _ p c =>
      have hadj := (M.bondSimpleGraph_adj _ p c).mp ((SimpleGraph.mem_edgeSet _).mp hpair)
      obtain ⟨e, he⟩ := (M.bondAdjacent_iff_exists_bondIn_connects orientation A p c).mp hadj.2
      refine ⟨e, Subtype.ext ?_⟩
      change s((⟨orientation.parentAtom e.1, _⟩ : M.AtomIn A),
        (⟨orientation.childAtom e.1, _⟩ : M.AtomIn A)) = s(p, c)
      rcases he with he | he
      · exact congrArg₂ (fun x y => s(x, y)) (Subtype.ext he.1) (Subtype.ext he.2)
      · rw [Sym2.eq_swap]
        exact congrArg₂ (fun x y => s(x, y)) (Subtype.ext he.2) (Subtype.ext he.1)

/-- Exact internal bond count of a nonempty induced tree, justified by the
actual endpoint bijection and the explicit unclosed no-parallel hypothesis. -/
theorem toy_bondNumberWithin_add_one_eq_card_of_tree (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments) {A : Finset M.Atom}
    (htree : (M.bondSimpleGraph A).IsTree) : M.bondNumberWithin orientation A + 1 = A.card := by
  classical
  have hcard := Fintype.card_congr (Equiv.ofBijective
    (M.toyBondGraphEdgeWithin orientation hacyclic A)
    ⟨M.toyBondGraphEdgeWithin_injective orientation hacyclic hC h104 A,
      M.toyBondGraphEdgeWithin_surjective orientation hacyclic A⟩)
  rw [M.card_bondIn] at hcard
  have htreecard := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
  simpa only [Nat.card_eq_fintype_card, ← hcard, Fintype.card_coe] using htreecard

/-- The localized sigma increment of an actual tree is its original number
of degree-three atoms minus one. -/
theorem toySigma_sdiff_tree_eq_three_count_sub_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (htree : (M.bondSimpleGraph A).IsTree)
    (hdegree : ∀ n ∈ A, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    M.toySigma (S \ A) - M.toySigma S =
      ((A ∩ M.toyDegreeThreeAtoms S).card : ℤ) - 1 := by
  classical
  have hpoint : ∀ a ∈ A, M.degreeIn S a +
      (if a ∈ M.toyDegreeThreeAtoms S then 1 else 0) = 4 := by
    intro a ha
    rcases hdegree a ha with h3 | h4
    · simp [M.mem_toyDegreeThreeAtoms, hAS ha, h3]
    · simp [M.mem_toyDegreeThreeAtoms, hAS ha, h4]
  have hsum : (∑ a ∈ A, M.degreeIn S a) + (A ∩ M.toyDegreeThreeAtoms S).card = 4 * A.card := by
    have heq := Finset.sum_congr rfl hpoint
    have hfilter : A.filter (fun a => a ∈ M.toyDegreeThreeAtoms S) = A ∩ M.toyDegreeThreeAtoms S := by
      ext a
      simp
    simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_boole, hfilter, Nat.cast_id, Nat.mul_comm] using heq
  have hb := M.toy_bondNumberWithin_add_one_eq_card_of_tree hpath.bondOrientation
    hacyclic hC h104 htree
  rw [M.toySigma_sdiff_degree_bond_formula hpath hC hAS]
  omega

/-- For the actual selected two-mark tree, the localized sigma increment
is exactly one, with every original bond and current degree accounted for. -/
theorem toySigma_sdiff_two_mark_tree_eq_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (htree : (M.bondSimpleGraph A).IsTree)
    (hdegree : ∀ n ∈ A, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2) :
    M.toySigma (S \ A) - M.toySigma S = 1 := by
  have h := M.toySigma_sdiff_tree_eq_three_count_sub_one hpath hacyclic hC h104 hAS htree hdegree
  norm_num only [htwo] at h
  exact h

end Boltzmann.Molecule.RawIncidence
