module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialUntouched
public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialForest

/-!
# Model II: marked components in an arbitrary current forest

Old surviving marks are retained either with their distinct newly marked
boundary atom or with their entire untouched original component. This gives
the exact final marked carrier needed for the forest potential estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Cleanup retains every old mark surviving the connected closure cut,
also when the original state has several components. -/
theorem toyThreeClosure_old_marks_retained_forest (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hsource : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    M.toyDegreeThreeAtoms S \ M.toyThreeClosure S A ⊆
      M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A) := by
  let B := M.toyThreeClosure S A
  let R := S \ B
  have hnew := M.toyThreeClosure_new_three_carrier hpath hacyclic hC h104 hAS hforest hA hAconn hdeg
  intro n hn
  have hnold := (Finset.mem_sdiff.mp hn).1
  have hnR : n ∈ R := Finset.mem_sdiff.mpr ⟨((M.mem_toyDegreeThreeAtoms S n).mp hnold).1,
    (Finset.mem_sdiff.mp hn).2⟩
  let c := M.atomBondComponent R ⟨n, hnR⟩
  apply (M.mem_toySelectedComponentAtoms R (M.toyThreeRetainedComponents R) ⟨n, hnR⟩).mpr
  by_cases hc : c ∈ Finset.univ.image (M.toyBoundaryComponent S B)
  · obtain ⟨q, _, hqc⟩ := Finset.mem_image.mp hc
    have hqR : q.1 ∈ R := (Finset.mem_filter.mp q.2).1
    have hq4 := M.toyThreeClosure_boundary_old_degree_four hdeg q.2
    have hn3 := ((M.mem_toyDegreeThreeAtoms S n).mp hnold).2
    have hnq : n ≠ q.1 := by intro heq; rw [heq] at hn3; omega
    have hnNew : n ∈ M.toyDegreeThreeAtoms R := by rw [hnew]; exact Finset.mem_union_left _ hn
    have hqNew : q.1 ∈ M.toyDegreeThreeAtoms R := by rw [hnew]; exact Finset.mem_union_right _ q.2
    have hnC : n ∈ M.toyBondComponentAtoms R c :=
      (M.toy_mem_bondComponentAtoms R c ⟨n, hnR⟩).mpr rfl
    have hqC : q.1 ∈ M.toyBondComponentAtoms R c :=
      (M.toy_mem_bondComponentAtoms R c ⟨q.1, hqR⟩).mpr hqc
    have hpair : ({n, q.1} : Finset M.Atom) ⊆
        M.toyBondComponentAtoms R c ∩ M.toyDegreeThreeAtoms R :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hnC, hnNew⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hqC, hqNew⟩)⟩
    rw [M.mem_toyThreeRetainedComponents]
    simpa only [Finset.card_pair hnq] using Finset.card_le_card hpair
  · exact M.toy_untouched_components_retained hpath hC S B hsource
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)

/-- The final marked carrier in an arbitrary forest is exactly the old
surviving marks together with the retained boundary atoms. -/
theorem toyThreeClosure_retained_three_carrier_forest (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hsource : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    M.toyDegreeThreeAtoms (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) =
      (M.toyDegreeThreeAtoms S \ M.toyThreeClosure S A) ∪
        (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A) ∩
          M.toyBoundaryAtoms S (M.toyThreeClosure S A)) := by
  have hkeep := M.toyThreeClosure_old_marks_retained_forest hpath hacyclic hC h104 hAS hforest hA hAconn hdeg hsource
  unfold toyThreeRetainedAtoms at hkeep ⊢
  rw [M.toy_three_selected_components hpath hC,
    M.toyThreeClosure_new_three_carrier hpath hacyclic hC h104 hAS hforest hA hAconn hdeg,
    Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hkeep]

/-- The forest version of (11.14), with `μ` the actual retained boundary
count. Untouched components are absent from this local change count. -/
theorem toy_equation1114_forest (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hsource : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℤ) -
      M.bondComponentNumber (M.toyDegreeThreeAtoms
        (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A))) ≤
      (M.toyThreeAdjacentComponents S A).card +
        2 * (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A) ∩
          M.toyBoundaryAtoms S (M.toyThreeClosure S A)).card := by
  let B := M.toyThreeClosure S A
  let T := M.toyThreeRetainedAtoms (S \ B)
  let Q := T ∩ M.toyBoundaryAtoms S B
  let O := M.toyDegreeThreeAtoms S \ B
  have hnew : M.toyDegreeThreeAtoms T = O ∪ Q :=
    M.toyThreeClosure_retained_three_carrier_forest hpath hacyclic hC h104 hAS hforest hA hAconn hdeg hsource
  have hOT : O ⊆ T :=
    M.toyThreeClosure_old_marks_retained_forest hpath hacyclic hC h104 hAS hforest hA hAconn hdeg hsource
  have hdegree : ∀ q ∈ Q, M.degreeIn T q = 3 := by
    intro q hq
    have hmark : q ∈ M.toyDegreeThreeAtoms T := hnew.symm ▸ Finset.mem_union_right O hq
    exact ((M.mem_toyDegreeThreeAtoms T q).mp hmark).2
  have hdrop := M.toy_degreeThree_union_component_drop hpath hacyclic hC hOT
    (show Q ⊆ T from Finset.inter_subset_left) hdegree
  rw [← hnew] at hdrop
  have hpartition := M.toyThreeClosure_old_component_partition S A
  change M.bondComponentNumber (M.toyDegreeThreeAtoms S) =
    (M.toyThreeAdjacentComponents S A).card + M.bondComponentNumber O at hpartition
  change (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℤ) -
    M.bondComponentNumber (M.toyDegreeThreeAtoms T) ≤ (M.toyThreeAdjacentComponents S A).card + 2 * Q.card
  omega

/-- Each complement component has at least one current marked atom:
affected components have their boundary mark, and untouched components
retain the original source marks. -/
theorem toyThreeClosure_components_have_mark (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hsource : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card)
    (c : M.BondComponent (S \ M.toyThreeClosure S A)) :
    1 ≤ (M.toyBondComponentAtoms (S \ M.toyThreeClosure S A) c ∩
      M.toyDegreeThreeAtoms (S \ M.toyThreeClosure S A)).card := by
  let B := M.toyThreeClosure S A
  let R := S \ B
  by_cases hc : c ∈ Finset.univ.image (M.toyBoundaryComponent S B)
  · obtain ⟨q, _, hqc⟩ := Finset.mem_image.mp hc
    have hqR : q.1 ∈ R := (Finset.mem_filter.mp q.2).1
    have hqC : q.1 ∈ M.toyBondComponentAtoms R c :=
      (M.toy_mem_bondComponentAtoms R c ⟨q.1, hqR⟩).mpr hqc
    have hq3 : q.1 ∈ M.toyDegreeThreeAtoms R := by
      rw [M.toyThreeClosure_new_three_carrier hpath hacyclic hC h104 hAS hforest hA hAconn hdeg]
      exact Finset.mem_union_right _ q.2
    exact Finset.one_le_card.mpr ⟨q.1, Finset.mem_inter.mpr ⟨hqC, hq3⟩⟩
  · have hkeep := M.toy_untouched_components_retained hpath hC S B hsource
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    have htwo := (M.mem_toyThreeRetainedComponents R c).mp hkeep
    exact le_trans (by decide : 1 ≤ 2) htwo

end Boltzmann.Molecule.RawIncidence
