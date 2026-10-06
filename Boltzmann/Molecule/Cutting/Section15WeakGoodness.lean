module

public import Boltzmann.Molecule.Cutting.Section15WeakSplitting
public import Boltzmann.Molecule.Cutting.ToyGoodnessSeparation
public import Boltzmann.Molecule.Section15ActivationEndpoints

/-!
# Section 15: actual weak cells imply goodness outside Y1

Source: Definition 12.16, Definition 9.4(3c), and Proposition 15.10(2),
printed pages 150, 83, and 184--185. Separation is proved from the actual
indicator branch and its derived marked set. It is not supplied globally,
and no all-33-good premise or almost-everywhere trajectory assertion is used.

The final theorem applies to every actual state-relative 33B piece inside
the unmarked base. Proving that a particular MAINTR output has that location
is a separate structural obligation, not part of this goodness predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

theorem section15WeakCell_unmarked_velocity
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom}
    {d : ℕ} {epsilon : ℝ} {profile : M.Section15WeakTest orientation A → Bool}
    {a : M.Atom} (ha : a ∈ A) (unmarked : a ∉ M.section15WeakMarks orientation profile)
    {p q : M.Port} (hp : M.portAtom p = a) (hq : M.portAtom q = a)
    (different : M.portEdge p ≠ M.portEdge q)
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (hz : z ∈ M.section15WeakCell orientation d epsilon profile) :
    initialLinkFarFactor d epsilon < dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 := by
  let test : M.Section15WeakTest orientation A := .inl
    ⟨⟨a, ha⟩, ⟨⟨p, (M.mem_portsAtAtom a p).mpr hp⟩,
      ⟨q, (M.mem_portsAtAtom a q).mpr hq⟩⟩⟩
  apply lt_of_not_ge
  intro close
  have holds : M.section15WeakTestHolds orientation d epsilon test z := ⟨different, close⟩
  have chosen := (M.section15WeakCell_test_iff orientation hz test).mp holds
  apply unmarked
  exact (M.mem_section15WeakMarks orientation profile a).mpr
    ⟨test, chosen, Finset.mem_singleton_self a⟩

theorem section15WeakCell_unmarked_time
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom}
    {d : ℕ} {epsilon : ℝ} {profile : M.Section15WeakTest orientation A → Bool}
    {a b : M.Atom} (ha : a ∈ A) (hb : b ∈ A)
    (unmarked : a ∉ M.section15WeakMarks orientation profile)
    (adjacent : M.BondAdjacent a b)
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (hz : z ∈ M.section15WeakCell orientation d epsilon profile) :
    initialLinkFarFactor d epsilon < |z.2 a - z.2 b| := by
  obtain ⟨e, ends⟩ := (M.section15_bondAdjacent_iff_exists_endpoints orientation a b).mp adjacent
  have inside : e ∈ M.bondsWithin orientation A := by
    apply (M.mem_bondsWithin orientation A e).mpr
    rcases ends with ⟨hp, hc⟩ | ⟨hc, hp⟩
    · exact ⟨hp ▸ ha, hc ▸ hb⟩
    · exact ⟨hp ▸ hb, hc ▸ ha⟩
  let test : M.Section15WeakTest orientation A := .inr ⟨e, inside⟩
  apply lt_of_not_ge
  intro close
  have holds : M.section15WeakTestHolds orientation d epsilon test z := by
    change |z.2 (orientation.parentAtom e) - z.2 (orientation.childAtom e)| ≤ _
    rcases ends with ⟨hp, hc⟩ | ⟨hc, hp⟩
    · simpa only [hp, hc] using close
    · simpa only [hp, hc, abs_sub_comm] using close
  have chosen := (M.section15WeakCell_test_iff orientation hz test).mp holds
  apply unmarked
  apply (M.mem_section15WeakMarks orientation profile a).mpr
  refine ⟨test, chosen, ?_⟩
  change a ∈ {orientation.parentAtom e, orientation.childAtom e}
  rcases ends with ⟨hp, _⟩ | ⟨hc, _⟩
  · simp [hp]
  · simp [hc]

/-- Actual bonds of a free piece remain adjacency of the original all-C
molecule, even when the surrounding state has already been cut. -/
theorem section15_pieceBondBetween_bondAdjacent
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {S B : Finset M.Atom} {a b : M.Atom} (bond : M.PieceBondBetween S B a b) :
    M.BondAdjacent a b := by
  obtain ⟨p, _, hp, _, _, _, sees, _⟩ := bond
  cases side : M.portSide p with
  | bottom =>
    apply Or.inl
    apply (M.toy_ovParent_iff_parent path allC).mp
    simpa only [hp] using M.ovParent_of_seesAtom_bottom side sees
  | top =>
    apply Or.inr
    apply (M.toy_ovParent_iff_parent path allC).mp
    simpa only [hp] using M.ovParent_of_seesAtom_top side sees

/-- The source good-33B inequalities follow on the whole actual profile
cell, with the same original end witnesses chosen before quantifying over z. -/
theorem section15WeakCell_goodThirtyThreeB
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (acyclic : M.ParentAcyclic) (top : M.AtomsHaveTwoTopPorts)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool)
    {S B : Finset M.Atom} (shape : M.PieceIsThirtyThreeB S B)
    (inside : B ⊆ A \ M.section15WeakMarks orientation profile) :
    M.ToyGoodThirtyThreeB d epsilon (M.section15WeakCell orientation d epsilon profile) S B := by
  obtain ⟨m, n, different, carrier, bond, _, _⟩ := shape.1
  have hm : m ∈ B := by simp [carrier]
  have hn : n ∈ B := by simp [carrier]
  have hmA := Finset.mem_sdiff.mp (inside hm)
  have hnA := Finset.mem_sdiff.mp (inside hn)
  obtain ⟨a, ha, p, q, hp, hq, hpq, hpe, hqe⟩ :=
    M.toy_piece_has_distinct_end_edges path allC acyclic top (S := S) ⟨m, hm⟩
  have haA := Finset.mem_sdiff.mp (inside ha)
  refine ⟨shape, m, n, different, carrier, allC m, allC n,
    a, ha, p, q, hp, hq, hpq, hpe, hqe, ?_, ?_⟩
  · intro z hz
    exact (M.section15WeakCell_unmarked_velocity orientation haA.1 haA.2 hp hq hpq hz).le
  · intro z hz
    exact (M.section15WeakCell_unmarked_time orientation hmA.1 hnA.1 hmA.2
      (M.section15_pieceBondBetween_bondAdjacent path allC bond) hz).le

end
end Boltzmann.Molecule.RawIncidence
