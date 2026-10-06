module

public import Boltzmann.Molecule.Cutting.ToyForest

/-!
# Definitions 11.4 and 11.13: the lower greedy cuts

Locked source: arXiv:2408.07818v3, printed pages 102--113.
The three-atom operation first cuts the whole `{r,s,t}` as free, then cuts
`r` as free inside it. The macro carrier and the ordered refinement are both
recorded. The surviving ambient state changes by the whole macro carrier.
The internal degrees are read on the existing ambient cut-state carrier,
as in the existing `PieceIsThirtyThreeA` definition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The `{33}` pattern of Definition 11.4(3), on the actual remaining atoms. -/
def ToyGreedyPair (M : RawIncidence) (S D : Finset M.Atom)
    (r s : M.Atom) : Prop :=
  r ∈ S ∩ D ∧ s ∈ S ∩ D ∧ r ≠ s ∧ M.BondAdjacent r s ∧
    M.degreeIn S r = 3 ∧ M.degreeIn S s = 3

/-- The `{343}` pattern of Definition 11.4(4), with distinguished first
degree-three atom `r` to be cut in the subsequent internal refinement. -/
def ToyGreedyTriple (M : RawIncidence) (S D : Finset M.Atom)
    (r s t : M.Atom) : Prop :=
  r ∈ S ∩ D ∧ s ∈ S ∩ D ∧ t ∈ S ∩ D ∧
    r ≠ s ∧ s ≠ t ∧ r ≠ t ∧ M.BondAdjacent r s ∧ M.BondAdjacent t s ∧
      M.degreeIn S r = 3 ∧ M.degreeIn S s = 4 ∧ M.degreeIn S t = 3

/-- One greedy operation, retaining the distinction between cutting the
macro and subsequently refining it. No shape or count conclusion is a field. -/
inductive ToyGreedyAction (M : RawIncidence)
  | pair (r s : M.Atom)
  | triple (r s t : M.Atom)

/-- The subset first cut as free by the operation. -/
def ToyGreedyAction.atoms {M : RawIncidence} : ToyGreedyAction M → Finset M.Atom
  | .pair r s => {r, s}
  | .triple r s t => {r, s, t}

/-- The ordered pieces inside the free macro. The first triple endpoint is
removed before the remaining two-atom piece is read. -/
def ToyGreedyAction.refinement {M : RawIncidence} :
    ToyGreedyAction M → List (Finset M.Atom)
  | .pair r s => [{r, s}]
  | .triple r s t => [{r}, {s, t}]

/-- Greedy priority: a triple can be selected only when no degree-three pair
remains, precisely the return to step (3) in Definition 11.4(4). -/
def ToyGreedyAction.Legal {M : RawIncidence} (S D : Finset M.Atom) :
    ToyGreedyAction M → Prop
  | .pair r s => M.ToyGreedyPair S D r s
  | .triple r s t =>
      (¬ ∃ a b, M.ToyGreedyPair S D a b) ∧ M.ToyGreedyTriple S D r s t

/-- Every legal greedy operation cuts a nonempty subset of the lower atoms. -/
theorem ToyGreedyAction.Legal.atoms_subset {M : RawIncidence}
    {S D : Finset M.Atom} {op : ToyGreedyAction M}
    (h : op.Legal S D) : op.atoms ⊆ S ∩ D := by
  cases op with
  | pair r s =>
      intro a ha
      simp only [ToyGreedyAction.atoms, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h.1
      · exact h.2.1
  | triple r s t =>
      intro a ha
      simp only [ToyGreedyAction.atoms, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.1

/-- A lower greedy step strictly decreases the remaining atom count. -/
theorem ToyGreedyAction.Legal.card_remaining_lt {M : RawIncidence}
    {S D : Finset M.Atom} {op : ToyGreedyAction M}
    (h : op.Legal S D) : (S \ op.atoms).card < S.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
  have hne : op.atoms.Nonempty := by cases op <;> simp [ToyGreedyAction.atoms]
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, (Finset.mem_inter.mp (h.atoms_subset ha)).1,
    fun hn => (Finset.mem_sdiff.mp hn).2 ha⟩

/-- A surviving bond is a bond in the two-atom free piece. No MONO condition
is needed for the undirected `{33}` shape. -/
theorem toy_pieceBondBetween_of_adjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S : Finset M.Atom} {r s : M.Atom}
    (hr : r ∈ S) (hs : s ∈ S) (hadj : M.BondAdjacent r s) :
    M.PieceBondBetween S {r, s} r s := by
  have one {a b : M.Atom} (ha : a ∈ S) (hb : b ∈ S)
      (hp : M.Parent a b) : M.PieceBondBetween S {a, b} a b := by
    obtain ⟨p, hpa, hside, hi, hne, hsees⟩ :=
      (M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨ha, hb, hp⟩
    obtain ⟨q, hqb, _, hsame, hback⟩ := M.exists_top_port_of_seesAtom_bottom hside hsees
    have hiq := (M.segmentIntact_congr S hsame).mp hi
    refine ⟨p, q, hpa, hqb, ?_, ?_, hsees, hpa ▸ hback⟩
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath hi (by simp)
        (hpa ▸ hne) hsees
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath hiq (by simp)
        (by rw [hqb]; exact hne.symm) (hpa ▸ hback)
  rcases hadj with h | h
  · exact one hr hs h
  · obtain ⟨p, q, hp, hq, hpf, hqf, hps, hqr⟩ := one hs hr h
    exact ⟨q, p, hq, hp, by simpa only [Finset.pair_comm] using hqf,
      by simpa only [Finset.pair_comm] using hpf, hqr, hps⟩

/-- The elementary `{33}` conclusion follows from the two actual degrees
and the retained bond, using the existing elementary predicate. -/
theorem toy_pieceIsThirtyThree_of_adjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S : Finset M.Atom} {r s : M.Atom}
    (hr : r ∈ S) (hs : s ∈ S) (hne : r ≠ s) (hadj : M.BondAdjacent r s)
    (h3r : M.degreeIn S r = 3) (h3s : M.degreeIn S s = 3) :
    M.PieceIsThirtyThree S {r, s} := by
  refine ⟨r, s, hne, rfl,
    M.toy_pieceBondBetween_of_adjacent hpath hacyclic hC hr hs hadj, ?_, ?_⟩
  · rw [M.pieceDegree_eq_degreeIn hpath (M.isRegular_of_isCMolecule hC) (by simp)]
    exact h3r
  · rw [M.pieceDegree_eq_degreeIn hpath (M.isRegular_of_isCMolecule hC) (by simp)]
    exact h3s

/-- Every legal pair action is an actual `{33}` free piece. -/
theorem toy_greedyPair_shape (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S D : Finset M.Atom} {r s : M.Atom}
    (h : M.ToyGreedyPair S D r s) : M.PieceIsThirtyThree S {r, s} :=
  M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hC
    (Finset.mem_inter.mp h.1).1 (Finset.mem_inter.mp h.2.1).1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

/-- Cutting an adjacent singleton lowers the surviving neighbor's degree
by exactly one under the explicit segment-uniqueness hypothesis. -/
theorem toy_adjacent_degree_erase (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S : Finset M.Atom} {r s : M.Atom} (hr : r ∈ S) (hs : s ∈ S)
    (hne : s ≠ r) (hadj : M.BondAdjacent r s) :
    M.degreeIn (S.erase r) s + 1 = M.degreeIn S s := by
  have hne' : (M.newlyFixedPortsAt S (S.erase r) s).Nonempty := by
    simpa only [Finset.sdiff_singleton_eq_erase] using
      M.toy_boundary_newlyFixed_nonempty hpath hacyclic hC
        (Finset.singleton_subset_iff.mpr hr) (Finset.mem_singleton_self r)
        (by simpa only [Finset.sdiff_singleton_eq_erase] using
          Finset.mem_erase.mpr ⟨hne, hs⟩) hadj
  have hpos := Finset.card_pos.mpr hne'
  have hle := M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic h104 (S := S) hne
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) (Finset.erase_subset r S)
    (Finset.mem_erase.mpr ⟨hne, hs⟩)
  omega

/-- With no degree-three pair present, the two degree-three endpoints of a
greedy triple are not adjacent. -/
theorem toy_greedyTriple_endpoints_not_adjacent (M : RawIncidence)
    {S D : Finset M.Atom} {r s t : M.Atom}
    (h : (ToyGreedyAction.triple r s t).Legal S D) :
    ¬ M.BondAdjacent r t := by
  obtain ⟨hnopair, hr, hs, ht, hrs, hst, hrt, hrsadj, htsadj, h3r, h4s, h3t⟩ := h
  intro hrtadj
  exact hnopair ⟨r, t, hr, ht, hrt, hrtadj, h3r, h3t⟩

/-- If two surviving toy atoms are not adjacent, removing one does not
alter the degree of the other. -/
theorem toy_degree_erase_of_not_adjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S : Finset M.Atom} {r t : M.Atom} (ht : t ∈ S.erase r)
    (hnot : ¬ M.BondAdjacent r t) : M.degreeIn (S.erase r) t = M.degreeIn S t := by
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) (Finset.erase_subset r S) ht
  have hempty : M.newlyFixedPortsAt S (S.erase r) t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨a, ha, hadj, _⟩ := M.toy_newlyFixed_cut_neighbor hpath hC
      (A := {r}) (by simpa only [Finset.sdiff_singleton_eq_erase] using ht)
      (by simpa only [Finset.sdiff_singleton_eq_erase] using hp)
    rw [Finset.mem_singleton] at ha
    exact hnot (ha ▸ hadj)
  simpa [hempty] using hsum

/-- Definition 11.4(4)'s ordered refinement produces `{3}` followed by
`{33}`: after removing the first endpoint the central degree is three and
the final endpoint's degree stays three. -/
theorem toy_greedyTriple_refinement_shape (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D : Finset M.Atom} {r s t : M.Atom}
    (h : (ToyGreedyAction.triple r s t).Legal S D) :
    M.PieceIsThree S {r} ∧ M.PieceIsThirtyThree (S.erase r) {s, t} := by
  have hnot := M.toy_greedyTriple_endpoints_not_adjacent h
  obtain ⟨_, hr, hs, ht, hrs, hst, hrt, hrsadj, htsadj, h3r, h4s, h3t⟩ := h
  have hrS := (Finset.mem_inter.mp hr).1
  have hsS := (Finset.mem_inter.mp hs).1
  have htS := (Finset.mem_inter.mp ht).1
  have hsrem := Finset.mem_erase.mpr ⟨hrs.symm, hsS⟩
  have htrem := Finset.mem_erase.mpr ⟨hrt.symm, htS⟩
  refine ⟨M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hC) h3r,
    M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hC hsrem htrem hst
      htsadj.symm ?_ ?_⟩
  · have := M.toy_adjacent_degree_erase hpath hacyclic hC h104 hrS hsS hrs.symm hrsadj
    omega
  · exact (M.toy_degree_erase_of_not_adjacent hpath hC htrem hnot).trans h3t

end Boltzmann.Molecule.RawIncidence
