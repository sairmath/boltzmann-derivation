module

public import Boltzmann.Molecule.Cutting.Section15GrowthCutPhaseDegree

/-!
# Forced original-identity pair in the ordered growth phase

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), page 186.
A live distinguished atom cannot pass through degree three at an adjacent
cut without being paired by the literal executor. Saturation bounds its
initial degree loss, while its two actual final activation bonds would
force degree at most two if it survived. Thus a real recorded pair occurs.
No terminal removal or pair count is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem section15GrowthCutPhase_remaining_subset (M : RawIncidence)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom) :
    (M.section15GrowthCutPhase m S added).2 ⊆ S := by
  induction added generalizing S with
  | nil => exact Finset.Subset.refl _
  | cons n rest ih => exact (ih _).trans Finset.sdiff_subset

private theorem degree_lower_after_single
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {S : Finset M.Atom} {m n : M.Atom}
    (nS : n ∈ S) (mS : m ∈ S) (different : m ≠ n)
    (lower : 3 ≤ M.degreeIn S m)
    (single : ¬ (m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3)) :
    3 ≤ M.degreeIn (S \ {n}) m := by
  rw [Finset.sdiff_singleton_eq_erase]
  by_cases adjacent : M.BondAdjacent n m
  · have notThree : M.degreeIn S m ≠ 3 := fun equal => single ⟨mS, adjacent, equal⟩
    have drop := M.toy_adjacent_degree_erase path acyclic allC noTwo nS mS different adjacent
    omega
  · rw [M.toy_degree_erase_of_not_adjacent path allC
      (Finset.mem_erase.mpr ⟨different, mS⟩) adjacent]
    exact lower

/-- If the distinguished atom were to survive, every preceding action
would have been a singleton; its degree stays at least three and the final
carrier is exactly the complement of the grown base. -/
theorem Section15OneBondGrowth.cutPhase_surviving_partner
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation C added B)
    {m : M.Atom} (outside : m ∉ B)
    (lower : 3 ≤ M.degreeIn (Finset.univ \ C) m)
    (survives : m ∈ (M.section15GrowthCutPhase m (Finset.univ \ C) added).2) :
    (M.section15GrowthCutPhase m (Finset.univ \ C) added).2 = Finset.univ \ B ∧
      3 ≤ M.degreeIn (M.section15GrowthCutPhase m (Finset.univ \ C) added).2 m := by
  induction growth with
  | nil => exact ⟨rfl, lower⟩
  | @cons C B rest n fresh _ _ _ _ tail ih =>
      have nB : n ∈ B := tail.subset (Finset.mem_insert_self _ _)
      have mC : m ∉ C := fun member => outside (tail.subset (Finset.mem_insert_of_mem member))
      have mS : m ∈ Finset.univ \ C := by simp [mC]
      have nS : n ∈ Finset.univ \ C := by simp [fresh]
      have different : m ≠ n := fun equal => outside (equal.symm ▸ nB)
      have notPair : ¬ (m ∈ Finset.univ \ C ∧ M.BondAdjacent n m ∧
          M.degreeIn (Finset.univ \ C) m = 3) := by
        intro pair
        have sub := M.section15GrowthCutPhase_remaining_subset m
          ((Finset.univ \ C) \ {n, m}) rest
        have member : m ∈ ((Finset.univ \ C) \ {n, m}) := sub (by
          simpa only [section15GrowthCutPhase, section15GrowthCutAction,
            ite_eq_left pair, ToyMainAction.atoms] using survives)
        exact (Finset.mem_sdiff.mp member).2 (by simp)
      have nextState : (Finset.univ \ C) \ {n} = Finset.univ \ insert n C := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.mem_insert]
        tauto
      have nextLower := degree_lower_after_single path acyclic allC noTwo
        nS mS different lower notPair
      rw [nextState] at nextLower
      have nextSurvives : m ∈ (M.section15GrowthCutPhase m
          (Finset.univ \ insert n C) rest).2 := by
        simpa only [section15GrowthCutPhase, section15GrowthCutAction,
          ite_eq_right notPair, ToyMainAction.atoms, nextState] using survives
      have result := ih outside nextLower nextSurvives
      simpa only [section15GrowthCutPhase, section15GrowthCutAction,
        ite_eq_right notPair, ToyMainAction.atoms, nextState] using result

/-- Saturation and genuine two-bond activation force the actual phase to
remove its distinguished atom. This uses original fullness only for the
initial degree lower bound, not as a replacement for the printed P15.1 input. -/
theorem Section15OneBondGrowth.cutPhase_activation_removed
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation (M.section15X orientation A ∪ A) added B)
    {m : M.Atom} (active : m ∈ M.section15XZero orientation B) :
    m ∉ (M.section15GrowthCutPhase m
      (Finset.univ \ (M.section15X orientation A ∪ A)) added).2 := by
  obtain ⟨outside, two⟩ := (M.mem_section15XZero orientation B m).mp active
  have oldOutside : m ∉ M.section15X orientation A ∪ A := fun member =>
    outside (growth.subset member)
  have lower := M.section15GrowthCut_degree_ge_three orientation path acyclic allC full top bottom
    noTwo oldOutside (fun e f he hf =>
      M.section15X_outside_at_most_one_bond orientation A oldOutside he hf)
  intro survives
  obtain ⟨finalState, finalLower⟩ := growth.cutPhase_surviving_partner path acyclic allC noTwo
    outside lower survives
  have finalUpper := M.section15GrowthCut_two_bonds_degree_le_two orientation allC top bottom
    (S := Finset.univ \ B)
    (Finset.disjoint_left.mpr (fun _ live member => (Finset.mem_sdiff.mp live).2 member)) two
  rw [finalState] at finalLower
  omega

private theorem exists_pair_of_missing (m : M.Atom) (S : Finset M.Atom)
    (added : List M.Atom) (notListed : m ∉ added) (live : m ∈ S)
    (missing : m ∉ (M.section15GrowthCutPhase m S added).2) :
    ∃ entry ∈ (M.section15GrowthCutPhase m S added).1,
      ∃ n : M.Atom, entry.2 = .upperPair n m := by
  induction added generalizing S with
  | nil => exact (missing live).elim
  | cons n rest ih =>
      by_cases pair : m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3
      · refine ⟨(S, .upperPair n m), ?_, n, rfl⟩
        simp only [section15GrowthCutPhase, section15GrowthCutAction, ite_eq_left pair]
        exact List.mem_cons_self
      · have different : m ≠ n := fun equal => notListed (List.mem_cons.mpr (Or.inl equal))
        have nextLive : m ∈ S \ {n} := by simp [live, different]
        have nextMissing : m ∉ (M.section15GrowthCutPhase m (S \ {n}) rest).2 := by
          simpa only [section15GrowthCutPhase, section15GrowthCutAction,
            ite_eq_right pair, ToyMainAction.atoms] using missing
        obtain ⟨entry, member, k, equal⟩ := ih (S \ {n})
          (fun h => notListed (List.mem_cons_of_mem n h)) nextLive nextMissing
        refine ⟨entry, ?_, k, equal⟩
        simpa only [section15GrowthCutPhase, section15GrowthCutAction,
          ite_eq_right pair, ToyMainAction.atoms] using List.mem_cons_of_mem (S, .upperSingle n) member

/-- The printed pair occurs in the actual recorded cutting trace, not in
an alternative execution or a list assumed to have a positive pair count. -/
theorem Section15OneBondGrowth.cutPhase_exists_activation_pair
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation (M.section15X orientation A ∪ A) added B)
    {m : M.Atom} (active : m ∈ M.section15XZero orientation B) :
    ∃ entry ∈ (M.section15GrowthCutPhase m
      (Finset.univ \ (M.section15X orientation A ∪ A)) added).1,
      ∃ n : M.Atom, entry.2 = .upperPair n m := by
  have outside := ((M.mem_section15XZero orientation B m).mp active).1
  apply exists_pair_of_missing
  · intro listed
    apply outside
    rw [growth.final_eq]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr listed)
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun member => outside (growth.subset member)
  · exact growth.cutPhase_activation_removed path acyclic allC full top bottom noTwo active

end
end Boltzmann.Molecule.RawIncidence
