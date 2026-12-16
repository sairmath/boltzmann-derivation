module

public import Boltzmann.Molecule.Cutting.ToyComponentMerge

/-!
# Section 11: the degree-three component closure of the selected region

Locked source: arXiv:2408.07818v3, printed pages 116–118,
Proposition 11.19, proof parts 2 and 4.

`B` consists of the selected no-bottom region `A` and the original degree-three
components meeting `A` or joined to it by a bond. All component identities use
the existing induced quotient. The results below concern this actual carrier
and its actual cut-state degree changes; they do not assume that a legal
3COMPUP loop has already been proved to cut exactly `B`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original degree-three components forming `B` in Proposition 11.19. -/
noncomputable def toyThreeAdjacentComponents (M : RawIncidence)
    (S A : Finset M.Atom) : Finset (M.BondComponent (M.toyDegreeThreeAtoms S)) := by
  classical
  exact Finset.univ.filter fun c => ∃ n : M.AtomIn (M.toyDegreeThreeAtoms S),
    M.atomBondComponent (M.toyDegreeThreeAtoms S) n = c ∧
      (n.1 ∈ A ∨ ∃ a ∈ A, M.BondAdjacent a n.1)

/-- The carrier `B`: the region and every original degree-three component
that meets it or is adjacent to it. -/
noncomputable def toyThreeClosure (M : RawIncidence)
    (S A : Finset M.Atom) : Finset M.Atom :=
  A ∪ M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
    (M.toyThreeAdjacentComponents S A)

/-- Every marked atom meeting or adjacent to the region belongs to the
selected family of whole degree-three components. -/
theorem toyThreeAdjacentComponents_mem_of_meets (M : RawIncidence)
    {S A : Finset M.Atom} (n : M.AtomIn (M.toyDegreeThreeAtoms S))
    (hn : n.1 ∈ A ∨ ∃ a ∈ A, M.BondAdjacent a n.1) :
    n.1 ∈ M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      (M.toyThreeAdjacentComponents S A) := by
  rw [M.mem_toySelectedComponentAtoms _ _ n]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, rfl, hn⟩

/-- The closure contains the original region. -/
theorem toyThreeClosure_contains (M : RawIncidence) (S A : Finset M.Atom) :
    A ⊆ M.toyThreeClosure S A := Finset.subset_union_left

/-- All closure atoms belonged to the original surviving molecule. -/
theorem toyThreeClosure_subset (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S) : M.toyThreeClosure S A ⊆ S := by
  intro n hn
  rcases Finset.mem_union.mp hn with hn | hn
  · exact hAS hn
  · exact (M.mem_toyDegreeThreeAtoms S n).mp
      (M.toySelectedComponentAtoms_subset _ _ hn) |>.1

/-- The degree-three atoms in `B` are exactly the selected whole original
components. In particular, the closure never removes just part of one of
those degree-three components. -/
theorem toyThreeClosure_inter_three (M : RawIncidence) (S A : Finset M.Atom) :
    M.toyThreeClosure S A ∩ M.toyDegreeThreeAtoms S =
      M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
        (M.toyThreeAdjacentComponents S A) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnB, hn3⟩ := Finset.mem_inter.mp hn
    rcases Finset.mem_union.mp hnB with hnA | hnC
    · exact M.toyThreeAdjacentComponents_mem_of_meets ⟨n, hn3⟩ (Or.inl hnA)
    · exact hnC
  · intro hn
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hn,
      M.toySelectedComponentAtoms_subset _ _ hn⟩

/-- The symbol `λ` in the proof of Proposition 11.19 is exactly the number
of induced degree-three components removed in `B`, by the canonical selected
component equivalence. -/
theorem toyThreeClosure_three_component_count (M : RawIncidence)
    (S A : Finset M.Atom) :
    M.bondComponentNumber (M.toyThreeClosure S A ∩ M.toyDegreeThreeAtoms S) =
      (M.toyThreeAdjacentComponents S A).card := by
  rw [M.toyThreeClosure_inter_three]
  exact M.toy_componentNumber_selected_eq _ _

/-- Every old degree-three neighbor of any closure atom is itself in `B`. -/
theorem toyThreeClosure_closed_at_three (M : RawIncidence)
    {S A : Finset M.Atom} {n m : M.Atom}
    (hn : n ∈ M.toyThreeClosure S A) (hm : m ∈ M.toyDegreeThreeAtoms S)
    (hadj : M.BondAdjacent n m) : m ∈ M.toyThreeClosure S A := by
  rcases Finset.mem_union.mp hn with hnA | hnC
  · exact Finset.mem_union_right _
      (M.toyThreeAdjacentComponents_mem_of_meets ⟨m, hm⟩ (Or.inr ⟨n, hnA, hadj⟩))
  · exact Finset.mem_union_right _
      (M.toySelectedComponentAtoms_closed _ _ hnC hm hadj)

/-- Attaching whole marked components that meet or are adjacent to a
connected region preserves connectedness, with every connecting path lying
inside the actual closure carrier. -/
theorem toyThreeClosure_preconnected (M : RawIncidence)
    {S A : Finset M.Atom} (hA : A.Nonempty)
    (hAconn : (M.bondSimpleGraph A).Preconnected) :
    (M.bondSimpleGraph (M.toyThreeClosure S A)).Preconnected := by
  classical
  let T := M.toyDegreeThreeAtoms S
  let C := M.toyThreeAdjacentComponents S A
  let R := M.toySelectedComponentAtoms T C
  let B := M.toyThreeClosure S A
  obtain ⟨root, hroot⟩ := hA
  have hAB : A ⊆ B := M.toyThreeClosure_contains S A
  have hRB : R ⊆ B := Finset.subset_union_right
  have hrootB := hAB hroot
  have hreachA (a : M.Atom) (ha : a ∈ A) :
      M.SameBondComponentWithin B ⟨root, hrootB⟩ ⟨a, hAB ha⟩ :=
    toy_sameBondComponent_mono hAB
      ((M.bondSimpleGraph_reachable_iff A _ _).mp (hAconn ⟨root, hroot⟩ ⟨a, ha⟩))
  have hreach : ∀ n : M.AtomIn B,
      M.SameBondComponentWithin B ⟨root, hrootB⟩ n := by
    intro n
    rcases Finset.mem_union.mp n.2 with hnA | hnR
    · exact hreachA n.1 hnA
    · have hnT := M.toySelectedComponentAtoms_subset T C hnR
      have hnC := (M.mem_toySelectedComponentAtoms T C ⟨n.1, hnT⟩).mp hnR
      obtain ⟨w, hwclass, hwmeet⟩ := (Finset.mem_filter.mp hnC).2
      have hwR : w.1 ∈ R := M.toyThreeAdjacentComponents_mem_of_meets w hwmeet
      have hwn : M.SameBondComponentWithin T w ⟨n.1, hnT⟩ :=
        (M.bondComponentMk_eq_iff T _ _).mp hwclass
      have hwnR : M.SameBondComponentWithin R ⟨w.1, hwR⟩ ⟨n.1, hnR⟩ :=
        M.toy_sameBondComponent_restrict_closed
          (fun _ hx _ hy hxy => M.toySelectedComponentAtoms_closed T C hx hy hxy)
          hwn hwR hnR
      have hwnB := toy_sameBondComponent_mono hRB hwnR
      have hrootw : M.SameBondComponentWithin B ⟨root, hrootB⟩ ⟨w.1, hRB hwR⟩ := by
        rcases hwmeet with hwA | ⟨a, ha, haw⟩
        · exact hreachA w.1 hwA
        · exact Relation.EqvGen.trans _ _ _ (hreachA a ha)
            (Relation.EqvGen.rel _ _ haw)
      exact Relation.EqvGen.trans _ _ _ hrootw hwnB
  intro n m
  exact (M.bondSimpleGraph_reachable_iff B n m).mpr
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hreach n)) (hreach m))

/-- Outside the boundary of an actual cut, no new fixed port is created. -/
theorem toy_no_boundary_degree_unchanged (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S B : Finset M.Atom} {q : M.Atom} (hq : q ∈ S \ B)
    (hnot : ¬ ∃ b ∈ B, M.BondAdjacent b q) :
    M.degreeIn (S \ B) q = M.degreeIn S q := by
  have hempty : M.newlyFixedPortsAt S (S \ B) q = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨b, hb, hadj, _⟩ := M.toy_newlyFixed_cut_neighbor hpath hC hq hp
    exact hnot ⟨b, hb, hadj⟩
  have h := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) Finset.sdiff_subset hq
  simpa only [hempty, Finset.card_empty, Nat.add_zero] using h

/-- A boundary atom outside `B` had degree four before the cut: any old
marked neighbor would already have been absorbed by the closure. -/
theorem toyThreeClosure_boundary_old_degree_four (M : RawIncidence)
    {S A : Finset M.Atom}
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {q : M.Atom} (hq : q ∈ M.toyBoundaryAtoms S (M.toyThreeClosure S A)) :
    M.degreeIn S q = 4 := by
  obtain ⟨hqR, b, hb, hbq⟩ := Finset.mem_filter.mp hq
  rcases hdeg q (Finset.mem_sdiff.mp hqR).1 with hthree | hfour
  · exact False.elim ((Finset.mem_sdiff.mp hqR).2
      (M.toyThreeClosure_closed_at_three hb
        ((M.mem_toyDegreeThreeAtoms S q).mpr ⟨(Finset.mem_sdiff.mp hqR).1, hthree⟩)
        hbq))
  · exact hfour

/-- Cutting connected `B` leaves only degree-three and degree-four atoms.
This is proved atom by atom using the single-new-fixed-port forest theorem. -/
theorem toyThreeClosure_remaining_degrees (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {q : M.Atom} (hq : q ∈ S \ M.toyThreeClosure S A) :
    M.degreeIn (S \ M.toyThreeClosure S A) q = 3 ∨
      M.degreeIn (S \ M.toyThreeClosure S A) q = 4 := by
  classical
  have hBconn := M.toyThreeClosure_preconnected (S := S) hA hAconn
  by_cases hboundary : ∃ b ∈ M.toyThreeClosure S A, M.BondAdjacent b q
  · obtain ⟨b, hb, hadj⟩ := hboundary
    have hfour := M.toyThreeClosure_boundary_old_degree_four hdeg
      (Finset.mem_filter.mpr ⟨hq, b, hb, hadj⟩)
    have hdrop := M.toy_boundary_degree_drop_one hpath hacyclic hC h104
      (M.toyThreeClosure_subset hAS) hforest hBconn hb hq hadj
    exact Or.inl (by omega)
  · rw [M.toy_no_boundary_degree_unchanged hpath hC hq hboundary]
    exact hdeg q (Finset.mem_sdiff.mp hq).1

/-- The new marked-atom carrier after cutting `B` consists exactly of the
old surviving marked atoms together with one new boundary atom in each
remaining component. This is a set equality derived from individual degrees. -/
theorem toyThreeClosure_new_three_carrier (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    M.toyDegreeThreeAtoms (S \ M.toyThreeClosure S A) =
      (M.toyDegreeThreeAtoms S \ M.toyThreeClosure S A) ∪
        M.toyBoundaryAtoms S (M.toyThreeClosure S A) := by
  classical
  have hBconn := M.toyThreeClosure_preconnected (S := S) hA hAconn
  ext q
  by_cases hq : q ∈ S \ M.toyThreeClosure S A
  · by_cases hboundary : ∃ b ∈ M.toyThreeClosure S A, M.BondAdjacent b q
    · have hqboundary : q ∈ M.toyBoundaryAtoms S (M.toyThreeClosure S A) :=
        Finset.mem_filter.mpr ⟨hq, hboundary⟩
      obtain ⟨b, hb, hadj⟩ := hboundary
      have hfour := M.toyThreeClosure_boundary_old_degree_four hdeg hqboundary
      have hdrop := M.toy_boundary_degree_drop_one hpath hacyclic hC h104
        (M.toyThreeClosure_subset hAS) hforest hBconn hb hq hadj
      have hqnew : q ∈ M.toyDegreeThreeAtoms (S \ M.toyThreeClosure S A) :=
        (M.mem_toyDegreeThreeAtoms _ q).mpr ⟨hq, by omega⟩
      exact ⟨fun _ => Finset.mem_union_right _ hqboundary, fun _ => hqnew⟩
    · have hunchanged := M.toy_no_boundary_degree_unchanged hpath hC hq hboundary
      have hqb : q ∉ M.toyBoundaryAtoms S (M.toyThreeClosure S A) :=
        fun h => hboundary (Finset.mem_filter.mp h).2
      simp only [mem_toyDegreeThreeAtoms, Finset.mem_union, Finset.mem_sdiff]
      simp only [hunchanged, hqb, or_false]
      tauto
  · have hqnew : q ∉ M.toyDegreeThreeAtoms (S \ M.toyThreeClosure S A) :=
      fun h => hq ((M.mem_toyDegreeThreeAtoms _ q).mp h).1
    have hqold : q ∉ M.toyDegreeThreeAtoms S \ M.toyThreeClosure S A := by
      intro h
      obtain ⟨hthree, hnot⟩ := Finset.mem_sdiff.mp h
      exact hq (Finset.mem_sdiff.mpr ⟨((M.mem_toyDegreeThreeAtoms S q).mp hthree).1, hnot⟩)
    have hqb : q ∉ M.toyBoundaryAtoms S (M.toyThreeClosure S A) :=
      fun h => hq (Finset.mem_filter.mp h).1
    simp only [hqnew, hqold, hqb, Finset.mem_union, or_self]

end Boltzmann.Molecule.RawIncidence
