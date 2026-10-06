module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPotential
public import Boltzmann.Molecule.Cutting.ToyProper

/-!
# Model II: the actual carriers after one-mark component cleanup

Every surviving old marked atom belongs to a retained component: that
component also contains its distinct newly marked boundary atom. Removing
whole other components leaves all degrees in the retained carrier unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The component carrier uses the original quotient identity of its atom. -/
theorem toy_mem_bondComponentAtoms (M : RawIncidence) (R : Finset M.Atom)
    (c : M.BondComponent R) (n : M.AtomIn R) :
    n.1 ∈ M.toyBondComponentAtoms R c ↔ M.atomBondComponent R n = c := by
  simp [toyBondComponentAtoms]

/-- Cutting away whole other components does not change a retained atom's degree. -/
theorem toy_degree_selected_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (R : Finset M.Atom) (C : Finset (M.BondComponent R))
    {n : M.Atom} (hn : n ∈ M.toySelectedComponentAtoms R C) :
    M.degreeIn (M.toySelectedComponentAtoms R C) n = M.degreeIn R n := by
  let T := M.toySelectedComponentAtoms R C
  have hTR : T ⊆ R := M.toySelectedComponentAtoms_subset R C
  have heq : R \ (R \ T) = T := by
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro ha
      exact ⟨hTR ha, fun h => h.2 ha⟩
  have hn' : n ∈ R \ (R \ T) := heq.symm ▸ hn
  have h := M.toy_degree_cut_of_not_adjacent hpath hC hn' ?_
  · simpa only [heq] using h
  · intro a ha hadj
    exact (Finset.mem_sdiff.mp ha).2 (M.toySelectedComponentAtoms_closed R C hn
      (Finset.mem_sdiff.mp ha).1 (M.bondAdjacent_symm hadj))

/-- Whole-component cleanup simply intersects the existing marked carrier. -/
theorem toy_three_selected_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (R : Finset M.Atom) (C : Finset (M.BondComponent R)) :
    M.toyDegreeThreeAtoms (M.toySelectedComponentAtoms R C) =
      M.toySelectedComponentAtoms R C ∩ M.toyDegreeThreeAtoms R := by
  ext n
  by_cases hn : n ∈ M.toySelectedComponentAtoms R C
  · have hnR := M.toySelectedComponentAtoms_subset R C hn
    simp only [mem_toyDegreeThreeAtoms, Finset.mem_inter, hn, hnR, true_and,
      M.toy_degree_selected_components hpath hC R C hn]
  · simp only [mem_toyDegreeThreeAtoms, Finset.mem_inter, hn, false_and]

/-- Every old marked atom surviving the closure cut lies in a component
with at least two current marked atoms, so cleanup retains it. -/
theorem toyThreeClosure_old_marks_retained (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    M.toyDegreeThreeAtoms S \ M.toyThreeClosure S A ⊆
      M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A) := by
  let B := M.toyThreeClosure S A
  let R := S \ B
  have hBS : B ⊆ S := M.toyThreeClosure_subset hAS
  have hB : B.Nonempty := hA.mono (M.toyThreeClosure_contains S A)
  have hnew := M.toyThreeClosure_new_three_carrier hpath hacyclic hC h104 hAS hforest hA hAconn hdeg
  intro n hn
  have hnold := (Finset.mem_sdiff.mp hn).1
  have hnR : n ∈ R := Finset.mem_sdiff.mpr ⟨((M.mem_toyDegreeThreeAtoms S n).mp hnold).1,
    (Finset.mem_sdiff.mp hn).2⟩
  let c := M.atomBondComponent R ⟨n, hnR⟩
  obtain ⟨q, hqc⟩ := M.toyBoundaryComponent_surjective hBS hB hconn c
  have hqR : q.1 ∈ R := (Finset.mem_filter.mp q.2).1
  have hq4 := M.toyThreeClosure_boundary_old_degree_four hdeg q.2
  have hn3 := ((M.mem_toyDegreeThreeAtoms S n).mp hnold).2
  have hnq : n ≠ q.1 := by intro heq; rw [heq] at hn3; omega
  have hnNew : n ∈ M.toyDegreeThreeAtoms R := by
    rw [hnew]
    exact Finset.mem_union_left _ hn
  have hqNew : q.1 ∈ M.toyDegreeThreeAtoms R := by
    rw [hnew]
    exact Finset.mem_union_right _ q.2
  have hnC : n ∈ M.toyBondComponentAtoms R c :=
    (M.toy_mem_bondComponentAtoms R c ⟨n, hnR⟩).mpr rfl
  have hqC : q.1 ∈ M.toyBondComponentAtoms R c :=
    (M.toy_mem_bondComponentAtoms R c ⟨q.1, hqR⟩).mpr hqc
  have hpair : ({n, q.1} : Finset M.Atom) ⊆
      M.toyBondComponentAtoms R c ∩ M.toyDegreeThreeAtoms R :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hnC, hnNew⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hqC, hqNew⟩)⟩
  apply (M.mem_toySelectedComponentAtoms R (M.toyThreeRetainedComponents R) ⟨n, hnR⟩).mpr
  rw [M.mem_toyThreeRetainedComponents]
  simpa only [Finset.card_pair hnq] using Finset.card_le_card hpair

/-- The retained new marked carrier is the disjoint-type union of all old
surviving marks and the boundary atoms belonging to retained components. -/
theorem toyThreeClosure_retained_three_carrier (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    M.toyDegreeThreeAtoms (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) =
      (M.toyDegreeThreeAtoms S \ M.toyThreeClosure S A) ∪
        (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A) ∩
          M.toyBoundaryAtoms S (M.toyThreeClosure S A)) := by
  have hkeep := M.toyThreeClosure_old_marks_retained hpath hacyclic hC h104 hAS hforest hconn hA hAconn hdeg
  unfold toyThreeRetainedAtoms at hkeep ⊢
  rw [M.toy_three_selected_components hpath hC,
    M.toyThreeClosure_new_three_carrier hpath hacyclic hC h104 hAS hforest hA hAconn hdeg,
    Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hkeep]

end Boltzmann.Molecule.RawIncidence
