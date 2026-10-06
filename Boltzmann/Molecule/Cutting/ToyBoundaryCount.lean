module

public import Boltzmann.Molecule.Cutting.ToyProper
public import Boltzmann.Molecule.Cutting.ToyComponentCount
public import Boltzmann.Molecule.Cutting.ToyForestCount

/-!
# Local degree-three counts behind equations (11.3)--(11.4)

Locked source: arXiv:2408.07818v3, printed pages 105--107.
First prove the exact set of newly degree-three atoms from the one-port
boundary theorem.  Its cardinality is taken only afterward.  The ambient
surviving state and the lower forest carrier are kept distinct throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- For a connected lower cut with degree-four boundary, the new degree-three
set is exactly the surviving old set together with the actual boundary atoms. -/
theorem toy_lower_degreeThree_set_after_cut (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D A : Finset M.Atom} (hDS : D ⊆ S) (hAD : A ⊆ D)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hconn : (M.bondSimpleGraph A).Preconnected)
    (hfour : ∀ q ∈ M.toyBoundaryAtoms D A, M.degreeIn S q = 4) :
    (D \ A) ∩ M.toyDegreeThreeAtoms (S \ A) =
      ((D ∩ M.toyDegreeThreeAtoms S) \ A) ∪ M.toyBoundaryAtoms D A := by
  classical
  have hboundary {q : M.Atom} (hq : q ∈ M.toyBoundaryAtoms D A) :
      M.degreeIn (S \ A) q = 3 := by
    obtain ⟨hqDA, a, ha, hadj⟩ := Finset.mem_filter.mp hq
    have hdrop := M.toy_lower_connected_degree_cut hpath hacyclic hC h104
      hDS hAD hforest hconn ha hqDA hadj
    have h4 := hfour q hq
    omega
  have hnotBoundary {q : M.Atom} (hq : q ∈ D \ A)
      (hnot : q ∉ M.toyBoundaryAtoms D A) :
      M.degreeIn (S \ A) q = M.degreeIn S q := by
    apply M.toy_degree_cut_of_not_adjacent hpath hC
      (Finset.mem_sdiff.mpr ⟨hDS (Finset.mem_sdiff.mp hq).1,
        (Finset.mem_sdiff.mp hq).2⟩)
    intro a ha hadj
    exact hnot (Finset.mem_filter.mpr ⟨hq, a, ha, hadj⟩)
  ext q
  constructor
  · rintro hq
    obtain ⟨hqDA, hqThree⟩ := Finset.mem_inter.mp hq
    by_cases hqb : q ∈ M.toyBoundaryAtoms D A
    · exact Finset.mem_union_right _ hqb
    · apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hqDA).1, ?_⟩,
        (Finset.mem_sdiff.mp hqDA).2⟩
      apply (M.mem_toyDegreeThreeAtoms S q).mpr
      have h3 := (M.mem_toyDegreeThreeAtoms (S \ A) q).mp hqThree
      exact ⟨hDS (Finset.mem_sdiff.mp hqDA).1, (hnotBoundary hqDA hqb) ▸ h3.2⟩
  · intro hq
    rcases Finset.mem_union.mp hq with hqOld | hqBoundary
    · obtain ⟨hqOld, hqNotA⟩ := Finset.mem_sdiff.mp hqOld
      obtain ⟨hqD, hqThree⟩ := Finset.mem_inter.mp hqOld
      have h3 := (M.mem_toyDegreeThreeAtoms S q).mp hqThree
      have hqDA := Finset.mem_sdiff.mpr ⟨hqD, hqNotA⟩
      have hqb : q ∉ M.toyBoundaryAtoms D A := by
        intro h
        have h4 := hfour q h
        omega
      refine Finset.mem_inter.mpr ⟨hqDA, (M.mem_toyDegreeThreeAtoms _ q).mpr ?_⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨h3.1, hqNotA⟩,
        (hnotBoundary hqDA hqb).trans h3.2⟩
    · have hqDA := (Finset.mem_filter.mp hqBoundary).1
      refine Finset.mem_inter.mpr ⟨hqDA, (M.mem_toyDegreeThreeAtoms _ q).mpr ?_⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨hDS (Finset.mem_sdiff.mp hqDA).1,
        (Finset.mem_sdiff.mp hqDA).2⟩, hboundary hqBoundary⟩

/-- The exact change in the lower degree-three count, obtained from the
proved disjoint set decomposition. -/
theorem toy_lower_degreeThree_card_after_cut (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D A : Finset M.Atom} (hDS : D ⊆ S) (hAD : A ⊆ D)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hconn : (M.bondSimpleGraph A).Preconnected)
    (hfour : ∀ q ∈ M.toyBoundaryAtoms D A, M.degreeIn S q = 4) :
    ((D \ A) ∩ M.toyDegreeThreeAtoms (S \ A)).card +
      (A ∩ M.toyDegreeThreeAtoms S).card =
      (D ∩ M.toyDegreeThreeAtoms S).card + (M.toyBoundaryAtoms D A).card := by
  classical
  have hdisj : Disjoint ((D ∩ M.toyDegreeThreeAtoms S) \ A)
      (M.toyBoundaryAtoms D A) := by
    apply Finset.disjoint_left.mpr
    intro q hq hqb
    have h3 := ((M.mem_toyDegreeThreeAtoms S q).mp
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2).2
    have h4 := hfour q hqb
    omega
  rw [M.toy_lower_degreeThree_set_after_cut hpath hacyclic hC h104 hDS hAD
    hforest hconn hfour, Finset.card_union_of_disjoint hdisj]
  have hinter : (D ∩ M.toyDegreeThreeAtoms S) ∩ A = A ∩ M.toyDegreeThreeAtoms S := by
    ext q
    simp only [Finset.mem_inter]
    constructor
    · tauto
    · rintro ⟨hqA, hq3⟩
      exact ⟨⟨hAD hqA, hq3⟩, hqA⟩
  have h := Finset.card_sdiff_add_card_inter (D ∩ M.toyDegreeThreeAtoms S) A
  rw [hinter] at h
  omega

/-- The lower potential in the proof of Proposition 11.7: the actual
degree-three count minus the actual number of lower induced components. -/
noncomputable def toyLowerPotential (M : RawIncidence) (S D : Finset M.Atom) : ℤ :=
  ((D ∩ M.toyDegreeThreeAtoms S).card : ℤ) - M.bondComponentNumber D

/-- For a connected lower carrier, the boundary terms cancel exactly:
the potential increment is one minus the number of cut degree-three atoms. -/
theorem toy_lowerPotential_connected_cut (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D A : Finset M.Atom} (hDS : D ⊆ S) (hAD : A ⊆ D) (hA : A.Nonempty)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hconn : (M.bondSimpleGraph A).Preconnected)
    (hDconn : (M.bondSimpleGraph D).Preconnected)
    (hfour : ∀ q ∈ M.toyBoundaryAtoms D A, M.degreeIn S q = 4) :
    M.toyLowerPotential (S \ A) (D \ A) - M.toyLowerPotential S D =
      1 - (A ∩ M.toyDegreeThreeAtoms S).card := by
  have hdegree := M.toy_lower_degreeThree_card_after_cut hpath hacyclic hC h104
    hDS hAD hforest hconn hfour
  have hcomp := M.toy_component_difference_after_connected_cut hAD hA hforest hconn
    hDconn
  unfold toyLowerPotential
  omega

/-- Operation (a) changes exactly one original lower degree from four to
three and therefore increases the lower potential by one. -/
theorem toy_lowerPotential_single_change (M : RawIncidence)
    {S T D : Finset M.Atom} (hDS : D ⊆ S) (hDT : D ⊆ T)
    {m : M.Atom} (hm : m ∈ D) (hfour : M.degreeIn S m = 4)
    (hthree : M.degreeIn T m = 3)
    (hother : ∀ n ∈ D, n ≠ m → M.degreeIn T n = M.degreeIn S n) :
    M.toyLowerPotential T D = M.toyLowerPotential S D + 1 := by
  classical
  have hset : D ∩ M.toyDegreeThreeAtoms T = insert m (D ∩ M.toyDegreeThreeAtoms S) := by
    ext q
    simp only [Finset.mem_inter, mem_toyDegreeThreeAtoms, Finset.mem_insert]
    by_cases hqm : q = m
    · subst q
      simp [hm, hDS hm, hDT hm, hthree]
    · constructor
      · rintro ⟨hqD, _, hq3⟩
        exact Or.inr ⟨hqD, hDS hqD, (hother q hqD hqm) ▸ hq3⟩
      · rintro (heq | ⟨hqD, _, hq3⟩)
        · exact False.elim (hqm heq)
        · exact ⟨hqD, hDT hqD, (hother q hqD hqm).trans hq3⟩
  have hmnot : m ∉ D ∩ M.toyDegreeThreeAtoms S := by
    intro h
    have h3 := ((M.mem_toyDegreeThreeAtoms S m).mp (Finset.mem_inter.mp h).2).2
    omega
  unfold toyLowerPotential
  rw [hset, Finset.card_insert_of_notMem hmnot]
  omega

/-- Every legal greedy macro removes exactly two current degree-three
atoms.  The center of a triple has degree four and is not counted. -/
theorem ToyGreedyAction.Legal.removed_degreeThree_card {M : RawIncidence}
    {S D : Finset M.Atom} {op : ToyGreedyAction M} (hop : op.Legal S D) :
    (op.atoms ∩ M.toyDegreeThreeAtoms S).card = 2 := by
  classical
  cases op with
  | pair r s =>
      obtain ⟨hr, hs, hrs, _, h3r, h3s⟩ := hop
      have hsub : ({r, s} : Finset M.Atom) ⊆ M.toyDegreeThreeAtoms S := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact (M.mem_toyDegreeThreeAtoms S a).mpr ⟨(Finset.mem_inter.mp hr).1, h3r⟩
        · have has := Finset.mem_singleton.mp ha
          subst a
          exact (M.mem_toyDegreeThreeAtoms S s).mpr ⟨(Finset.mem_inter.mp hs).1, h3s⟩
      change (({r, s} : Finset M.Atom) ∩ _).card = 2
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hrs]
  | triple r s t =>
      obtain ⟨_, hr, hs, ht, hrs, hst, hrt, _, _, h3r, h4s, h3t⟩ := hop
      have hr3 : r ∈ M.toyDegreeThreeAtoms S :=
        (M.mem_toyDegreeThreeAtoms S r).mpr ⟨(Finset.mem_inter.mp hr).1, h3r⟩
      have hs3 : s ∉ M.toyDegreeThreeAtoms S := by
        intro hs3
        have := (M.mem_toyDegreeThreeAtoms S s).mp hs3 |>.2
        omega
      have ht3 : t ∈ M.toyDegreeThreeAtoms S :=
        (M.mem_toyDegreeThreeAtoms S t).mpr ⟨(Finset.mem_inter.mp ht).1, h3t⟩
      have hset : ({r, s, t} : Finset M.Atom) ∩ M.toyDegreeThreeAtoms S = {r, t} := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hqr | hqs | hqt, hq3⟩
          · exact Or.inl hqr
          · exact False.elim (hs3 (hqs ▸ hq3))
          · exact Or.inr hqt
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hr3⟩
          · exact ⟨Or.inr (Or.inr rfl), ht3⟩
      change (({r, s, t} : Finset M.Atom) ∩ _).card = 2
      rw [hset, Finset.card_pair hrt]

/-- A current boundary atom of a legal greedy cut has degree four.  This
follows from the per-atom cut effect and the already-proved no-degree-two
invariant, before taking any degree sums. -/
theorem ToyGreedyAction.Legal.boundary_degree_four {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R S D : Finset M.Atom} {op : ToyGreedyAction M}
    (hop : op.Legal S D) (h : M.ToyNearProper R S D) (hDS : D ⊆ S)
    (hforest : (M.bondSimpleGraph D).IsAcyclic) :
    ∀ q ∈ M.toyBoundaryAtoms D op.atoms, M.degreeIn S q = 4 := by
  intro q hq
  obtain ⟨hqDA, a, ha, hadj⟩ := Finset.mem_filter.mp hq
  have hAD : op.atoms ⊆ D := fun _ ha => (Finset.mem_inter.mp (hop.atoms_subset ha)).2
  have hdrop := M.toy_lower_connected_degree_cut hpath hacyclic hC h104
    hDS hAD hforest hop.preconnected ha hqDA hadj
  have hbefore := h.degree_three_or_four (Finset.mem_sdiff.mp hqDA).1
  have hafter := (hop.nearProper hpath hacyclic hC h104 h hDS hforest).degree_three_or_four hqDA
  omega

/-- The exact lower-potential increment for a connected cut in an arbitrary
lower forest. Untouched components are retained by their original identities. -/
theorem toy_lowerPotential_cut (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D A : Finset M.Atom} (hDS : D ⊆ S) (hAD : A ⊆ D) (hA : A.Nonempty)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hconn : (M.bondSimpleGraph A).Preconnected)
    (hfour : ∀ q ∈ M.toyBoundaryAtoms D A, M.degreeIn S q = 4) :
    M.toyLowerPotential (S \ A) (D \ A) - M.toyLowerPotential S D =
      1 - (A ∩ M.toyDegreeThreeAtoms S).card := by
  have hdegree := M.toy_lower_degreeThree_card_after_cut hpath hacyclic hC h104
    hDS hAD hforest hconn hfour
  have hcomp := M.toy_forest_component_difference hAD hA hforest hconn
  unfold toyLowerPotential
  omega

/-- Each legal `{33}` or `{343}` greedy operation decreases the lower
potential by exactly one, as in the proof of equation (11.4). -/
theorem ToyGreedyAction.Legal.lowerPotential_drop_one {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R S D : Finset M.Atom} {op : ToyGreedyAction M}
    (hop : op.Legal S D) (h : M.ToyNearProper R S D) (hDS : D ⊆ S)
    (hforest : (M.bondSimpleGraph D).IsAcyclic) :
    M.toyLowerPotential (S \ op.atoms) (D \ op.atoms) =
      M.toyLowerPotential S D - 1 := by
  have hAD : op.atoms ⊆ D := fun _ ha => (Finset.mem_inter.mp (hop.atoms_subset ha)).2
  have hA : op.atoms.Nonempty := by cases op <;> simp [ToyGreedyAction.atoms]
  have hdelta := M.toy_lowerPotential_cut hpath hacyclic hC h104 hDS hAD hA
    hforest hop.preconnected (hop.boundary_degree_four hpath hacyclic hC h104 h hDS hforest)
  rw [hop.removed_degreeThree_card] at hdelta
  omega

/-- The greedy part of equation (11.4) telescopes along its actual ordered
macro cuts. Every recorded macro accounts for one unit of potential loss. -/
theorem ToyGreedyRun.lowerPotential {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R S D T E : Finset M.Atom} {ops : List (ToyGreedyAction M)}
    (run : M.ToyGreedyRun S D ops T E) (h : M.ToyNearProper R S D)
    (hDS : D ⊆ S) (hforest : (M.bondSimpleGraph D).IsAcyclic) :
    M.toyLowerPotential T E = M.toyLowerPotential S D - ops.length := by
  induction run with
  | nil => simp
  | @cons S D T E op ops hop tail ih =>
      have hstep := hop.lowerPotential_drop_one hpath hacyclic hC h104 h hDS hforest
      have htail := ih (hop.nearProper hpath hacyclic hC h104 h hDS hforest)
        (Finset.sdiff_subset_sdiff hDS (Finset.Subset.refl _))
        (M.toy_forest_subset Finset.sdiff_subset hforest)
      simp only [List.length_cons]
      omega

/-- Cutting a degree-three singleton from a proper lower forest preserves
the lower potential. This is operation (b), or a final `{3}` cut. -/
theorem ToyProper.lowerPotential_erase_three {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D : Finset M.Atom} (h : M.ToyProper S D) (hDS : D ⊆ S)
    (hdeg : ∀ n ∈ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {m : M.Atom} (hm : m ∈ D) (h3 : M.degreeIn S m = 3) :
    M.toyLowerPotential (S.erase m) (D.erase m) = M.toyLowerPotential S D := by
  classical
  have hconn : (M.bondSimpleGraph {m}).Preconnected := by
    intro a b
    have hab : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans
      (Finset.mem_singleton.mp b.2).symm)
    subst b
    exact SimpleGraph.Reachable.refl _
  have hfour : ∀ q ∈ M.toyBoundaryAtoms D {m}, M.degreeIn S q = 4 := by
    intro q hq
    obtain ⟨hqDA, a, ha, hadj⟩ := Finset.mem_filter.mp hq
    have ham := Finset.mem_singleton.mp ha
    subst a
    have hqD := (Finset.mem_sdiff.mp hqDA).1
    rcases hdeg q hqD with hq3 | hq4
    · exact False.elim (h.2.1 m hm q hqD hadj ⟨h3, hq3⟩)
    · exact hq4
  have hmThree : m ∈ M.toyDegreeThreeAtoms S :=
    (M.mem_toyDegreeThreeAtoms S m).mpr ⟨hDS hm, h3⟩
  have hcount : (({m} : Finset M.Atom) ∩ M.toyDegreeThreeAtoms S).card = 1 := by
    rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hmThree)]
    simp
  have hdelta := M.toy_lowerPotential_cut hpath hacyclic hC h104 hDS
    (Finset.singleton_subset_iff.mpr hm) (Finset.singleton_nonempty m) hforest hconn hfour
  rw [hcount, Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hdelta
  omega

/-- Actual operation (a): cutting one external atom with exactly one lower
neighbor of degree four increases the lower potential by one. -/
theorem toy_lowerPotential_erase_external (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D : Finset M.Atom} (hDS : D ⊆ S)
    {n m : M.Atom} (hn : n ∈ S) (hnD : n ∉ D) (hm : m ∈ D)
    (h4 : M.degreeIn S m = 4) (hadj : M.BondAdjacent n m)
    (hunique : ∀ q ∈ D, M.BondAdjacent n q → q = m) :
    M.toyLowerPotential (S.erase n) D = M.toyLowerPotential S D + 1 := by
  have hDT : D ⊆ S.erase n := by
    intro q hq
    exact Finset.mem_erase.mpr ⟨fun heq => hnD (heq ▸ hq), hDS hq⟩
  have hmn : m ≠ n := fun heq => hnD (heq ▸ hm)
  have hdrop := M.toy_adjacent_degree_erase hpath hacyclic hC h104 hn (hDS hm) hmn hadj
  apply M.toy_lowerPotential_single_change hDS hDT hm h4 (by omega)
  intro q hq hqm
  exact M.toy_degree_erase_of_not_adjacent hpath hC (hDT hq)
    (fun hnq => hqm (hunique q hq hnq))

end Boltzmann.Molecule.RawIncidence
