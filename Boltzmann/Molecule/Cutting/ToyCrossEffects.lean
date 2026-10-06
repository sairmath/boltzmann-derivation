module

public import Boltzmann.Molecule.Cutting.ToyProper

/-!
# Exact lower effects of one upper cut

Locked source: arXiv:2408.07818v3, operations (a)--(b) on printed pages
104--105, also used in Proposition 11.14. Neighbor uniqueness is obtained
from the actual cross-bond fiber. Simultaneously cutting the upper and lower
partners has exactly the same surviving lower degrees as cutting the lower
partner alone; the original reference state is retained explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- An upper/lower adjacency has the upper-to-lower direction specified in
Definition 11.1. -/
theorem toy_parent_of_upper_lower_adjacent (M : RawIncidence)
    {U D : Finset M.Atom} (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {n m : M.Atom} (hn : n ∈ U) (hm : m ∈ D) (hadj : M.BondAdjacent n m) :
    M.Parent n m := hadj.resolve_right (hreverse m hm n hn)

/-- Each upper/lower adjacency has an actual cross-bond witness, with the
same lower endpoint. -/
theorem toy_crossAt_witness_of_adjacent (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D : Finset M.Atom}
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {n m : M.Atom} (hn : n ∈ U) (hm : m ∈ D) (hadj : M.BondAdjacent n m) :
    ∃ e ∈ M.toyCrossAt orientation U D n, orientation.childAtom e = m := by
  obtain ⟨e, hne, hme⟩ := (orientation.parent_iff_exists_bondEdge n m).mp
    (M.toy_parent_of_upper_lower_adjacent hreverse hn hm hadj)
  refine ⟨e, (M.mem_toyCrossAt orientation U D n e).mpr ⟨?_, hne.symm⟩, hme.symm⟩
  exact (M.mem_toyCrossBonds orientation U D e).mpr ⟨hne ▸ hn, hme ▸ hm⟩

/-- The at-most-one cross-bond condition implies at most one lower neighbor
of an upper atom, by equality of the actual bond identities. -/
theorem ToyAtMostOneCross.lower_neighbor_unique {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {n a b : M.Atom} (hn : n ∈ U) (ha : a ∈ D) (hb : b ∈ D)
    (hna : M.BondAdjacent n a) (hnb : M.BondAdjacent n b) : a = b := by
  obtain ⟨e, he, hea⟩ := M.toy_crossAt_witness_of_adjacent orientation hreverse hn ha hna
  obtain ⟨f, hf, hfb⟩ := M.toy_crossAt_witness_of_adjacent orientation hreverse hn hb hnb
  have hef := Finset.card_le_one.mp (hcross n hn) e he f hf
  exact hea.symm.trans ((congrArg orientation.childAtom hef).trans hfb)

/-- Outside the original `X`, an upper atom has no lower neighbor. -/
theorem toy_no_lower_neighbor_of_not_mem_X (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D : Finset M.Atom}
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {n m : M.Atom} (hn : n ∈ U) (hm : m ∈ D)
    (hnotX : n ∉ M.toyX orientation U D) : ¬ M.BondAdjacent n m := by
  intro hadj
  obtain ⟨e, he, _⟩ := M.toy_crossAt_witness_of_adjacent orientation hreverse hn hm hadj
  exact hnotX ((M.mem_toyX orientation U D n).mpr ⟨hn, e, he⟩)

/-- The local properness invariant depends only on the actual degrees on
its displayed lower carrier. -/
theorem ToyNearProper.congr_state {M : RawIncidence} {R S T D : Finset M.Atom}
    (h : M.ToyNearProper R S D) (heq : ∀ n ∈ D, M.degreeIn T n = M.degreeIn S n) :
    M.ToyNearProper R T D := by
  refine ⟨h.proper, h.referenceDegrees, ?_, ?_⟩
  · intro n hn
    rw [heq n hn]
    exact h.changes n hn
  · intro a b hab ha hb
    apply h.separated a b hab
    · rwa [heq a.1 a.2] at ha
    · rwa [heq b.1 b.2] at hb

/-- A proper reference state is its own local invariant, with no changed
lower atoms. -/
theorem ToyProper.nearProper_refl {M : RawIncidence} {S D : Finset M.Atom}
    (h : M.ToyProper S D)
    (hdeg : ∀ n ∈ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    M.ToyNearProper S S D :=
  ⟨h, hdeg, fun _ _ => Or.inl rfl, fun _ _ _ ha _ => False.elim (ha rfl)⟩

/-- With no surviving lower neighbor, removing an external upper atom
preserves every lower degree, and therefore preserves properness. -/
theorem ToyProper.erase_external_without_neighbor {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S D : Finset M.Atom} (h : M.ToyProper S D) (hDS : D ⊆ S)
    (hdeg : ∀ n ∈ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {n : M.Atom} (hnD : n ∉ D) (hnot : ∀ q ∈ D, ¬ M.BondAdjacent n q) :
    M.ToyNearProper S (S.erase n) D := by
  apply (h.nearProper_refl hdeg).congr_state
  intro q hq
  exact M.toy_degree_erase_of_not_adjacent hpath hC
    (Finset.mem_erase.mpr ⟨fun heq => hnD (heq ▸ hq), hDS hq⟩) (hnot q hq)

/-- In operation (b), deleting the upper partner as well has no further
lower effect: its only lower neighbor is the lower atom already removed. -/
theorem toy_lower_degree_cross_pair (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S D : Finset M.Atom} (hDS : D ⊆ S) {n m q : M.Atom} (hnD : n ∉ D)
    (hunique : ∀ r ∈ D, M.BondAdjacent n r → r = m) (hq : q ∈ D.erase m) :
    M.degreeIn (S \ {n, m}) q = M.degreeIn (S.erase m) q := by
  have hqD := (Finset.mem_erase.mp hq).2
  have heq : S \ {n, m} = (S.erase m).erase n := by ext x; simp [and_comm, and_assoc]
  rw [heq]
  apply M.toy_degree_erase_of_not_adjacent hpath hC
  · exact Finset.mem_erase.mpr ⟨fun heq => hnD (heq ▸ hqD),
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, hDS hqD⟩⟩
  · intro hadj
    exact (Finset.mem_erase.mp hq).1 (hunique q hqD hadj)

/-- An actual upper/lower pair cut realizes operation (b) on the lower
forest, including the original lower degree-three and forest hypotheses. -/
theorem ToyProper.cut_cross_pair {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D : Finset M.Atom} (h : M.ToyProper S D) (hDS : D ⊆ S)
    (hdeg : ∀ n ∈ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {n m : M.Atom} (hnD : n ∉ D) (hm : m ∈ D) (h3 : M.degreeIn S m = 3)
    (hunique : ∀ q ∈ D, M.BondAdjacent n q → q = m) :
    M.ToyNearProper S (S \ {n, m}) (D.erase m) := by
  apply (h.erase_three hpath hacyclic hC h104 hDS hdeg hforest hm h3).congr_state
  intro q hq
  exact M.toy_lower_degree_cross_pair hpath hC hDS hnD hunique hq

end Boltzmann.Molecule.RawIncidence
