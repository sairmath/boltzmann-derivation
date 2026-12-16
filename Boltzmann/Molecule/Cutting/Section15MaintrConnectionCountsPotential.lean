module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreInvariant
public import Boltzmann.Molecule.Cutting.ToyMainPotential

/-!
# The actual MAINTR core lower-potential telescope

Locked source: arXiv:2408.07818v3, Proposition 15.10 proof, page 185,
referring to the potential argument used in Proposition 13.13. The
literal core has the same local lower changes already proved in Section
11: a crossing upper singleton adds one, greedy repair subtracts one,
and an unsplit cross pair or final three-singleton preserves potential.
The near-proper reference, degrees and forest restriction are derived
along the actual run, not stored as count or gain assumptions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The exact local change of the genuine lower potential, reusing the
existing proper/near-proper forest lemmas for each literal core operation. -/
theorem Section15MaintrCoreStep.lowerPotential
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {A U S₀ S T : Finset M.Atom} {op : ToyMainAction M}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (step : M.Section15MaintrCoreStep A U S op T) (subset : S ⊆ S₀)
    (near : ∃ R, M.ToyNearProper R S (S ∩ A)) :
    M.toyLowerPotential T (T ∩ A) = M.toyLowerPotential S (S ∩ A) +
      (if op.isLowerSingleChange S A then 1 else 0) - (if op.isLowerGreedy then 1 else 0) := by
  obtain ⟨R, near⟩ := near
  have degrees := fun q member => near.degree_three_or_four (n := q) member
  have forest := M.toy_forest_subset (show S ∩ A ⊆ S₀ ∩ A from
    fun _ member => Finset.mem_inter.mpr
      ⟨subset (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩) initial.forest
  have outside {n : M.Atom} (member : n ∈ S ∩ U) : n ∉ A :=
    fun inA => Finset.disjoint_left.mp initial.disjoint inA (Finset.mem_inter.mp member).2
  have unique {n : M.Atom} (member : n ∈ S ∩ U) :
      ∀ a ∈ S ∩ A, ∀ b ∈ S ∩ A, M.BondAdjacent n a → M.BondAdjacent n b → a = b := by
    intro a ha b hb first second
    exact initial.uniqueBaseNeighbor n
      (Finset.mem_inter.mpr ⟨subset (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩)
      a (Finset.mem_inter.mpr ⟨subset (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩)
      b (Finset.mem_inter.mpr ⟨subset (Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp hb).2⟩) first second
  have eraseBase {n : M.Atom} (notBase : n ∉ A) : S.erase n ∩ A = S ∩ A := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · tauto
    · rintro ⟨inS, inA⟩
      exact ⟨⟨fun equal => notBase (equal ▸ inA), inS⟩, inA⟩
  have pairBase {n p : M.Atom} (notBase : n ∉ A) :
      (S \ {n, p}) ∩ A = (S ∩ A).erase p := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, not_or]
    constructor
    · tauto
    · rintro ⟨different, inS, inA⟩
      exact ⟨⟨inS, fun equal => notBase (equal ▸ inA), different⟩, inA⟩
  cases step with
  | @upperSingle n _ lowest noThree =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy, ite_false, sub_zero]
      rw [Finset.sdiff_singleton_eq_erase, eraseBase (outside lowest.1)]
      by_cases neighbor : ∃ m ∈ S ∩ A, M.BondAdjacent n m
      · rw [ite_eq_left neighbor]
        obtain ⟨m, member, adjacent⟩ := neighbor
        have four : M.degreeIn S m = 4 := by
          rcases degrees m member with three | four
          · exact False.elim (noThree ⟨m, member, adjacent, three⟩)
          · exact four
        exact M.toy_lowerPotential_erase_external path acyclic allC noTwo Finset.inter_subset_left
          (Finset.mem_inter.mp lowest.1).1 (fun inA => outside lowest.1 (Finset.mem_inter.mp inA).2)
          member four adjacent (fun q hq edge => unique lowest.1 q hq m member edge adjacent)
      · rw [ite_eq_right neighbor, add_zero]
        apply M.toyLowerPotential_congr_state Finset.inter_subset_left
        · intro q member
          exact Finset.mem_erase.mpr
            ⟨fun equal => outside lowest.1 (equal ▸ (Finset.mem_inter.mp member).2), (Finset.mem_inter.mp member).1⟩
        · intro q member
          apply M.toy_degree_erase_of_not_adjacent path allC
          · exact Finset.mem_erase.mpr
              ⟨fun equal => outside lowest.1 (equal ▸ (Finset.mem_inter.mp member).2), (Finset.mem_inter.mp member).1⟩
          · exact fun edge => neighbor ⟨q, member, edge⟩
  | upperPair proper lowest member adjacent three =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy, ite_false, add_zero, sub_zero]
      rw [pairBase (outside lowest.1)]
      exact proper.lowerPotential_cross_pair path acyclic allC noTwo Finset.inter_subset_left
        degrees forest (fun inA => outside lowest.1 (Finset.mem_inter.mp inA).2) member three
        (fun q hq edge => unique lowest.1 q hq _ member edge adjacent)
  | @repair action _ legal =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy, ite_false, ite_true, add_zero]
      have base : (S \ action.atoms) ∩ A = (S ∩ A) \ action.atoms := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [base]
      exact legal.inter.lowerPotential_drop_one path acyclic allC noTwo near Finset.inter_subset_left forest
  | @finalSingle n proper _ member three =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy, ite_false, add_zero, sub_zero]
      have base : S.erase n ∩ A = (S ∩ A).erase n := by
        ext q
        simp only [Finset.mem_erase, Finset.mem_inter]
        tauto
      rw [Finset.sdiff_singleton_eq_erase, base]
      exact proper.lowerPotential_erase_three path acyclic allC noTwo Finset.inter_subset_left
        degrees forest member three

/-- The local potential identities telescope on the original chronological
recorded core, with current states and actual operation labels unchanged. -/
theorem Section15MaintrCoreRun.lowerPotential
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {A U S₀ S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (run : M.Section15MaintrCoreRun A U S steps T) (subset : S ⊆ S₀)
    (near : ∃ R, M.ToyNearProper R S (S ∩ A)) :
    M.toyLowerPotential T (T ∩ A) = M.toyLowerPotential S (S ∩ A) +
      ((steps.filter fun e => e.2.isLowerSingleChange e.1 A).length : ℤ) -
      (steps.filter fun e => e.2.isLowerGreedy).length := by
  induction run with
  | nil => simp
  | @cons S T V op steps step tail ih =>
      have localChange := step.lowerPotential path acyclic allC noTwo initial subset near
      have nextSubset : T ⊆ S₀ := by rw [step.remaining_eq]; exact Finset.sdiff_subset.trans subset
      have later := ih nextSubset (step.nearProper path acyclic allC noTwo initial subset near)
      by_cases single : op.isLowerSingleChange S A <;>
        by_cases greedy : op.isLowerGreedy <;>
          simp [single, greedy] at localChange ⊢ <;> omega

/-- In an exhausted core the number of crossing singleton changes is
at most the number of greedy pair events plus the original initial base
component number. This is derived from the genuine potential, not assumed. -/
theorem Section15MaintrCoreRun.single_changes_le_greedy_add_components
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (initial : M.Section15MaintrCorePreprocessed A U S)
    (run : M.Section15MaintrCoreRun A U S steps T) (finished : T ∩ A = ∅) :
    (steps.filter fun e => e.2.isLowerSingleChange e.1 A).length ≤
      (steps.filter fun e => e.2.isLowerGreedy).length + M.bondComponentNumber (S ∩ A) := by
  have telescope := run.lowerPotential path acyclic allC noTwo initial (Finset.Subset.refl _)
    ⟨S, initial.proper.nearProper_refl initial.degrees⟩
  rw [finished, M.toyLowerPotential_empty] at telescope
  unfold toyLowerPotential at telescope
  omega

end
end Boltzmann.Molecule.RawIncidence
