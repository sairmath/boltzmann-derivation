module

public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCountsPotential
public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCounts
public import Boltzmann.Molecule.Cutting.ToyMainGain

/-!
# Original cross-bond charges of the actual MAINTR core

Locked source: arXiv:2408.07818v3, Proposition 15.10 proof, page 185.
The original cross edges are counted at their first actual removal. The
existing Section 11 distinct-port charge bounds and lower potential give
the stronger estimate `live connections <= 5 * pair events + components`.
No desired connection gain or final pair-count inequality is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Deleting the original two-bond seed leaves at most one original
cross bond per surviving upper atom, including possible parallel bonds. -/
theorem section15Maintr_preprocessed_atMostOneCross
    (orientation : M.BondOrientationWellFormed) (A S : Finset M.Atom)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A)) :
    M.ToyAtMostOneCross orientation (S ∩ M.section15XPlus orientation A) A := by
  intro n member
  apply Finset.card_le_one.mpr
  intro e first f second
  by_contra distinct
  obtain ⟨firstCross, firstParent⟩ := (M.mem_toyCrossAt orientation _ _ n e).mp first
  obtain ⟨secondCross, secondParent⟩ := (M.mem_toyCrossAt orientation _ _ n f).mp second
  have firstChild := ((M.mem_toyCrossBonds orientation _ _ e).mp firstCross).2
  have secondChild := ((M.mem_toyCrossBonds orientation _ _ f).mp secondCross).2
  have seed : n ∈ M.section15XPlusZero orientation A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,
      (fun base => Finset.disjoint_left.mp (M.section15MaintrSelectedState_disjoint orientation A)
        base (Finset.mem_inter.mp member).2),
      e, f, distinct, ⟨firstParent, firstChild⟩, ⟨secondParent, secondChild⟩⟩
  exact Finset.disjoint_left.mp seedGone (Finset.mem_inter.mp member).1 seed

/-- Each actual local core operation has the same proved one/four bond
charge used in the existing model-I counting argument. -/
theorem Section15MaintrCoreStep.connection_charge
    (orientation : M.BondOrientationWellFormed) (top : M.AtomsHaveTwoTopPorts)
    {A U S₀ S T : Finset M.Atom} {op : ToyMainAction M}
    (disjoint : Disjoint A U)
    (cross : M.ToyAtMostOneCross orientation (S₀ ∩ U) A)
    (reverse : ∀ a ∈ A, ∀ u ∈ U, ¬ M.Parent a u)
    (step : M.Section15MaintrCoreStep A U S op T) (subset : S ⊆ S₀) :
    (M.toyBrokenCrossBonds orientation (S₀ ∩ U) A S op.atoms).card ≤
      (if op.isLowerSingleChange S A then 1 else 0) + 4 * (if op.isPairOrGreedy then 1 else 0) := by
  have sides : Disjoint (S₀ ∩ U) A := disjoint.symm.mono Finset.inter_subset_right (Finset.Subset.refl _)
  have direction : ∀ a ∈ A, ∀ u ∈ S₀ ∩ U, ¬ M.Parent a u :=
    fun a ha u hu => reverse a ha u (Finset.mem_inter.mp hu).2
  have upper {n : M.Atom} (member : n ∈ S ∩ U) : n ∈ S₀ ∩ U :=
    Finset.mem_inter.mpr ⟨subset (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩
  cases step with
  | @upperSingle n _ lowest _ =>
      simp only [ToyMainAction.atoms, ToyMainAction.isLowerSingleChange,
        ToyMainAction.isPairOrGreedy, Bool.false_eq_true, ite_false, mul_zero, add_zero]
      by_cases neighbor : ∃ m ∈ S ∩ A, M.BondAdjacent n m
      · rw [ite_eq_left neighbor]
        exact M.toy_upperSingle_cross_le_one orientation sides cross (upper lowest.1)
      · rw [ite_eq_right neighbor, M.toy_upperSingle_cross_eq_zero_of_no_neighbor orientation sides
          (upper lowest.1) (by simpa using neighbor)]
        simp
  | upperPair _ lowest member adjacent _ =>
      have bound := M.toy_crossPair_cross_le_two orientation top (S := S) sides cross direction
        (upper lowest.1) (Finset.mem_inter.mp member).2 adjacent
      simpa only [ToyMainAction.atoms, ToyMainAction.isLowerSingleChange,
        ToyMainAction.isPairOrGreedy, ite_false, ite_true, mul_one, zero_add] using bound.trans (by omega : 2 ≤ 4)
  | @repair action _ legal =>
      cases action with
      | pair r s =>
          have bound := M.toy_greedyPair_cross_bound orientation top sides legal
          simpa only [ToyMainAction.atoms, ToyGreedyAction.atoms, ToyMainAction.isLowerSingleChange,
            ToyMainAction.isPairOrGreedy, ite_false, ite_true, mul_one, zero_add] using bound.trans (by omega : 3 ≤ 4)
      | triple r s t =>
          simpa only [ToyMainAction.atoms, ToyGreedyAction.atoms, ToyMainAction.isLowerSingleChange,
            ToyMainAction.isPairOrGreedy, ite_false, ite_true, mul_one, zero_add] using
            M.toy_greedyTriple_cross_bound orientation top sides legal.2
  | finalSingle _ exhausted _ _ =>
      have empty : S ∩ (S₀ ∩ U) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n member
        have impossible : n ∈ S ∩ U := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp member).1, (Finset.mem_inter.mp (Finset.mem_inter.mp member).2).2⟩
        simp only [exhausted, Finset.notMem_empty] at impossible
      rw [M.toyBrokenCrossBonds_eq_empty_of_upper_empty orientation empty]
      simp

/-- Summed first-break charges telescope on the genuine current carriers. -/
theorem Section15MaintrCoreRun.connection_telescope
    (orientation : M.BondOrientationWellFormed) (V D : Finset M.Atom)
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T) :
    (steps.map fun e => (M.toyBrokenCrossBonds orientation V D e.1 e.2.atoms).card).sum +
      (M.toyLiveCrossBonds orientation V D T).card = (M.toyLiveCrossBonds orientation V D S).card := by
  induction run with
  | nil => simp
  | @cons S T final op steps step _ ih =>
      have count := M.toyBrokenCrossBonds_card orientation V D S op.atoms
      rw [← step.remaining_eq] at count
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The local port charges sum to the actual singleton-change and
pair/greedy event counts; no final gain inequality is assumed. -/
theorem Section15MaintrCoreRun.connection_charge
    (orientation : M.BondOrientationWellFormed) (top : M.AtomsHaveTwoTopPorts)
    {A U S₀ S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (disjoint : Disjoint A U) (cross : M.ToyAtMostOneCross orientation (S₀ ∩ U) A)
    (reverse : ∀ a ∈ A, ∀ u ∈ U, ¬ M.Parent a u)
    (run : M.Section15MaintrCoreRun A U S steps T) (subset : S ⊆ S₀) :
    (steps.map fun e => (M.toyBrokenCrossBonds orientation (S₀ ∩ U) A e.1 e.2.atoms).card).sum ≤
      (steps.filter fun e => e.2.isLowerSingleChange e.1 A).length +
        4 * (steps.filter fun e => e.2.isPairOrGreedy).length := by
  induction run with
  | nil => simp
  | @cons S T V op steps step tail ih =>
      have head := step.connection_charge orientation top disjoint cross reverse subset
      have later := ih (show T ⊆ S₀ by rw [step.remaining_eq]; exact Finset.sdiff_subset.trans subset)
      by_cases single : op.isLowerSingleChange S A <;>
        by_cases paired : op.isPairOrGreedy <;>
          simp only [single, paired, Bool.false_eq_true, ite_true, ite_false,
            add_zero, zero_add, mul_zero, mul_one] at head <;>
          simp [single, paired] <;> omega

/-- Greedy repairs are a subset of the actual pair-producing events. -/
theorem section15Maintr_greedy_count_le_pair_events
    (steps : List (Finset M.Atom × ToyMainAction M)) :
    (steps.filter fun e => e.2.isLowerGreedy).length ≤
      (steps.filter fun e => e.2.isPairOrGreedy).length := by
  induction steps with
  | nil => simp
  | cons entry rest ih =>
      obtain ⟨S, op⟩ := entry
      cases op <;> simp_all [ToyMainAction.isLowerGreedy, ToyMainAction.isPairOrGreedy]
      omega

/-- Quantitative first-break/potential bound for the actual exhausted
core, with every original live bond counted once. -/
theorem Section15MaintrCoreRun.connections_le_five_pair_events
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed) (top : M.AtomsHaveTwoTopPorts)
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (initial : M.Section15MaintrCorePreprocessed A U S)
    (cross : M.ToyAtMostOneCross orientation (S ∩ U) A)
    (reverse : ∀ a ∈ A, ∀ u ∈ U, ¬ M.Parent a u)
    (run : M.Section15MaintrCoreRun A U S steps T)
    (baseFinished : T ∩ A = ∅) (upperFinished : T ∩ U = ∅) :
    (M.toyLiveCrossBonds orientation U A S).card ≤
      5 * (steps.filter fun e => e.2.isPairOrGreedy).length + M.bondComponentNumber (S ∩ A) := by
  have initialBonds : M.toyLiveCrossBonds orientation (S ∩ U) A S = M.toyLiveCrossBonds orientation U A S := by
    ext e
    simp only [M.mem_toyLiveCrossBonds, M.mem_toyCrossBonds, Finset.mem_inter]
    tauto
  have empty : T ∩ (S ∩ U) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n member
    have impossible : n ∈ T ∩ U := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp member).1, (Finset.mem_inter.mp (Finset.mem_inter.mp member).2).2⟩
    simp only [upperFinished, Finset.notMem_empty] at impossible
  have telescope := run.connection_telescope orientation (S ∩ U) A
  rw [M.toyLiveCrossBonds_eq_empty_of_upper_empty orientation empty, Finset.card_empty, Nat.add_zero, initialBonds] at telescope
  have charge := run.connection_charge orientation top initial.disjoint cross reverse (Finset.Subset.refl _)
  rw [telescope] at charge
  have potential := run.single_changes_le_greedy_add_components path acyclic allC noTwo initial baseFinished
  have greedy := section15Maintr_greedy_count_le_pair_events steps
  omega

end
end Boltzmann.Molecule.RawIncidence
