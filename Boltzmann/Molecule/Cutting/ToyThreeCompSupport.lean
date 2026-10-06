module

public import Boltzmann.Molecule.Cutting.ToyThreeCompRun

/-!
# Section 11: the selected sweep cuts only its component closure

Locked source: arXiv:2408.07818v3, printed page 117,
Proposition 11.19, proof part 2.

The support argument retains the actual forest boundary: a neighbor outside
connected `B` cannot already have lost a port while its unique neighbor in
`B` still survives. Hence it cannot be the degree-three partner of a cut
atom in `A`. Degree-two cleanup likewise cannot cut outside `B`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original cut-neighbor theorem for arbitrary nested current states. -/
theorem toy_newlyFixed_neighbor_of_subset (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S R : Finset M.Atom} (hRS : R ⊆ S) {q : M.Atom} (hq : q ∈ R)
    {p : M.Port} (hp : p ∈ M.newlyFixedPortsAt S R q) :
    ∃ b ∈ S, b ∉ R ∧ M.BondAdjacent b q := by
  have heq := Finset.sdiff_sdiff_eq_self hRS
  have hq' : q ∈ S \ (S \ R) := heq.symm ▸ hq
  have hp' : p ∈ M.newlyFixedPortsAt S (S \ (S \ R)) q := heq.symm ▸ hp
  obtain ⟨b, hb, hbq, _⟩ := M.toy_newlyFixed_cut_neighbor hpath hC hq' hp'
  exact ⟨b, (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2, hbq⟩

/-- If a boundary atom's unique neighbor in connected `B` still survives,
then no previous cut inside `B` has changed that boundary atom's degree. -/
theorem toy_boundary_degree_unchanged_while_neighbor_survives (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S B R : Finset M.Atom} (hBS : B ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hBconn : (M.bondSimpleGraph B).Preconnected)
    (hRS : R ⊆ S) (hremain : S \ B ⊆ R)
    {m q : M.Atom} (hmB : m ∈ B) (hmR : m ∈ R)
    (hq : q ∈ S \ B) (hadj : M.BondAdjacent m q) :
    M.degreeIn R q = M.degreeIn S q := by
  have hqR := hremain hq
  have hempty : M.newlyFixedPortsAt S R q = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨b, hbS, hbR, hbq⟩ := M.toy_newlyFixed_neighbor_of_subset hpath hC hRS hqR hp
    have hbB : b ∈ B := by
      by_contra hbB
      exact hbR (hremain (Finset.mem_sdiff.mpr ⟨hbS, hbB⟩))
    have hmb := congrArg Subtype.val
      (M.toy_forest_boundary_endpoints_unique hBS hforest hBconn
        ⟨m, hmB⟩ ⟨b, hbB⟩ ⟨q, hq⟩ ⟨q, hq⟩ hadj hbq (Relation.EqvGen.refl _)).1
    have hmb' : m = b := hmb
    exact hbR (hmb' ▸ hmR)
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) hRS hqR
  simpa only [hempty, Finset.card_empty, Nat.add_zero] using hsum

/-- During a sweep that has cut only inside `B`, every outside survivor has
degree at least three, because cutting all of `B` still leaves it degree
three or four and degree cannot increase under additional cuts. -/
theorem toyThreeClosure_outside_degree_ge_three (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A R : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hremain : S \ M.toyThreeClosure S A ⊆ R)
    {q : M.Atom} (hq : q ∈ S \ M.toyThreeClosure S A) : 3 ≤ M.degreeIn R q := by
  have hafter := M.toyThreeClosure_remaining_degrees hpath hacyclic hC h104
    hAS hforest hA hAconn hdeg hq
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) hremain hq
  omega

/-- Each genuine UP cut with its focused atom in `A` is contained in the
source's actual closure `B`. This includes the forced degree-two cleanup
outside `A`, and proves that no exceptional outside pair can occur. -/
theorem toyThreeComp_upStep_cut_subset_closure (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {st st' : UpState M} {cut : Finset M.Atom} (hstep : M.UpStep st cut st')
    (hinv : M.UpInvariant st) (hfocus : st.focus ⊆ A)
    (hRS : st.remaining ⊆ S) (hremain : S \ M.toyThreeClosure S A ⊆ st.remaining) :
    cut ⊆ M.toyThreeClosure S A := by
  classical
  have hAinB := M.toyThreeClosure_contains S A
  cases hstep with
  | @degTwo n _ hn htwo =>
      apply Finset.singleton_subset_iff.mpr
      by_contra hnB
      have hge := M.toyThreeClosure_outside_degree_ge_three hpath hacyclic hC h104
        hAS hforest hA hAconn hdeg hremain (Finset.mem_sdiff.mpr ⟨hRS hn, hnB⟩)
      omega
  | chooseDegThree _ _ _ => simp
  | chooseAny _ _ _ _ => simp
  | @cutSingle m hm _ => exact Finset.singleton_subset_iff.mpr (hAinB (hfocus hm.1))
  | @cutPair m k hm _ hk _ hkthree hparent =>
      have hmA := hfocus hm.1
      have hmB := hAinB hmA
      have hmR := hinv.focus_subset hm.1
      have hkB : k ∈ M.toyThreeClosure S A := by
        by_contra hkB
        have hkoutside := Finset.mem_sdiff.mpr ⟨hRS hk, hkB⟩
        have hadj : M.BondAdjacent m k := by
          rcases hparent with h | h
          · exact Or.inr ((M.toy_ovParentIn_iff hpath hacyclic hC).mp h).2.2
          · exact Or.inl ((M.toy_ovParentIn_iff hpath hacyclic hC).mp h).2.2
        have hfour := M.toyThreeClosure_boundary_old_degree_four hdeg
          (Finset.mem_filter.mpr ⟨hkoutside, m, hmB, hadj⟩)
        have hunchanged := M.toy_boundary_degree_unchanged_while_neighbor_survives hpath hC
          (M.toyThreeClosure_subset hAS) hforest
          (M.toyThreeClosure_preconnected (S := S) hA hAconn)
          hRS hremain hmB hmR hkoutside hadj
        omega
      exact Finset.insert_subset_iff.mpr ⟨hmB, Finset.singleton_subset_iff.mpr hkB⟩

/-- A surviving initially degree-three atom adjacent to an already cut atom
has degree at most two. The strict loss is proved from a specific fixed port. -/
theorem toy_old_three_adjacent_cut_le_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S R : Finset M.Atom} (hRS : R ⊆ S)
    {q b : M.Atom} (hq : q ∈ R) (hbS : b ∈ S) (hbR : b ∉ R)
    (hadj : M.BondAdjacent q b) (hthree : M.degreeIn S q = 3) : M.degreeIn R q ≤ 2 := by
  have heq := Finset.sdiff_sdiff_eq_self hRS
  have hbCut : b ∈ S \ R := Finset.mem_sdiff.mpr ⟨hbS, hbR⟩
  have hqRemain : q ∈ S \ (S \ R) := heq.symm ▸ hq
  have hpos := Finset.card_pos.mpr
    (M.toy_boundary_newlyFixed_nonempty hpath hacyclic hC Finset.sdiff_subset
      hbCut hqRemain (M.bondAdjacent_symm hadj))
  rw [heq] at hpos
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) hRS hq
  omega

/-- After all of `A` and all degree-two atoms have been removed, none of the
original degree-three components attached to `A` can survive. This proves
the converse support direction in the source's assertion that exactly `B`
is cut, by propagating along an actual original marked-component path. -/
theorem toyThreeClosure_removed_after_region_and_twos (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S A R : Finset M.Atom} (hAS : A ⊆ S) (hRS : R ⊆ S)
    (hAremoved : ∀ n ∈ A, n ∉ R)
    (hdegree : ∀ n ∈ R, 3 ≤ M.degreeIn R n) :
    ∀ n ∈ M.toyThreeClosure S A, n ∉ R := by
  classical
  intro n hnB hnR
  rcases Finset.mem_union.mp hnB with hnA | hnClosure
  · exact hAremoved n hnA hnR
  · let T := M.toyDegreeThreeAtoms S
    let C := M.toyThreeAdjacentComponents S A
    have hnT := M.toySelectedComponentAtoms_subset T C hnClosure
    have hnC := (M.mem_toySelectedComponentAtoms T C ⟨n, hnT⟩).mp hnClosure
    obtain ⟨w, hwclass, hwmeet⟩ := (Finset.mem_filter.mp hnC).2
    have hwR : w.1 ∉ R := by
      rcases hwmeet with hwA | ⟨a, haA, haw⟩
      · exact hAremoved w.1 hwA
      · intro hwR
        have hle := M.toy_old_three_adjacent_cut_le_two hpath hacyclic hC hRS hwR
          (hAS haA) (hAremoved a haA) (M.bondAdjacent_symm haw)
          ((M.mem_toyDegreeThreeAtoms S w.1).mp w.2).2
        have hge := hdegree w.1 hwR
        omega
    have hwn := (M.bondSimpleGraph_reachable_iff T w ⟨n, hnT⟩).mpr
      ((M.bondComponentMk_eq_iff T _ _).mp hwclass)
    rw [SimpleGraph.reachable_iff_reflTransGen] at hwn
    obtain ⟨q, ⟨b, hb, hbq⟩, _⟩ := M.toy_last_boundary_on_path
      (A := T \ R) hwn (Finset.mem_sdiff.mpr ⟨w.2, hwR⟩)
      (by intro h; exact (Finset.mem_sdiff.mp h).2 hnR)
    have hqT := (Finset.mem_sdiff.mp q.2).1
    have hqR : q.1 ∈ R := by
      by_contra hqR
      exact (Finset.mem_sdiff.mp q.2).2 (Finset.mem_sdiff.mpr ⟨hqT, hqR⟩)
    have hle := M.toy_old_three_adjacent_cut_le_two hpath hacyclic hC hRS hqR
      ((M.mem_toyDegreeThreeAtoms S b).mp (Finset.mem_sdiff.mp hb).1).1
      (Finset.mem_sdiff.mp hb).2 (M.bondAdjacent_symm hbq)
      ((M.mem_toyDegreeThreeAtoms S q.1).mp hqT).2
    have hge := hdegree q.1 hqR
    omega

end Boltzmann.Molecule.RawIncidence
