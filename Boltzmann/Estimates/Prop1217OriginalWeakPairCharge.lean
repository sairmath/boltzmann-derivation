module

public import Boltzmann.Estimates.Prop1217ActualTallyCutOrder
public import Boltzmann.Estimates.Prop1217RemovedCNeighbor

/-!
# Charge each original weak pair to its actual later singleton

The two original atoms are located in this same complete tally. Their
recorded steps are distinct, so the proved free-first chronology selects
the later one and proves the earlier atom absent there. Original arity
then forces a Three with an actual fixed end. Under the original D's
explicit Definition 8.16 order faithfulness for this very tree, the time
witness makes that later piece good. No PriorAtom witness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem singleton_step {M : RawIncidence} (T : M.proposition1217Tally)
    (V : Finset M.Atom) (inside : V ⊆ T.start) (shapes : q1215SingletonsOn M T.steps V)
    (n : M.Atom) (member : n ∈ V) :
    ∃ sa ∈ T.steps, sa.2 = {n} ∧
      (M.pieceDegree sa.1 {n} n = 3 ∨ M.pieceDegree sa.1 {n} n = 4) := by
  obtain ⟨sa, inSteps, inPiece⟩ := q1217_tally_atom_cut T n (inside member)
  rcases shapes sa inSteps n member inPiece with ⟨a, single, degree⟩ | ⟨a, single, degree⟩
  · have equal : n = a := Finset.mem_singleton.mp (single ▸ inPiece)
    subst a
    exact ⟨sa, inSteps, single, Or.inl (by simpa only [single] using degree)⟩
  · have equal : n = a := Finset.mem_singleton.mp (single ▸ inPiece)
    subst a
    exact ⟨sa, inSteps, single, Or.inr (by simpa only [single] using degree)⟩

/-- Every original unordered weak pair is charged to a real good Three
step of the same tally. Its other original C-atom is already removed.
Order faithfulness is an explicit property of the same D and actual tree. -/
theorem q1217_original_weak_pair_charge
    {M : RawIncidence} (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally) (V : Finset M.Atom)
    (inside : V ⊆ T.start) (shapes : q1215SingletonsOn M T.steps V)
    (orders : D.OrdersBy (q1217StepsCutTree M T.steps))
    (pair : Finset M.Atom) (member : pair ∈ M.definition1216WeaklyDegeneratePairs D V) :
    ∃ sa ∈ T.steps, ∃ a b : M.Atom,
      pair = {a, b} ∧ M.definition1216WeaklyDegeneratePair D a b ∧
      sa.2 = {b} ∧ a ∉ sa.1 ∧ M.pieceDegree sa.1 {b} b = 3 ∧ M.IsGoodPiece sa.1 sa.2 D := by
  classical
  obtain ⟨⟨subset, size⟩, a, inA, b, inB, weak⟩ := definition1216_mem_weaklyDegeneratePairs.mp member
  have pairEq : ({a, b} : Finset M.Atom) = pair := by
    apply Finset.eq_of_subset_of_card_le
    · intro n member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · exact inA
      · exact inB
    · simp [size, weak.1]
  obtain ⟨sa, stepA, singleA, degreeA⟩ := singleton_step T V inside shapes a (subset inA)
  obtain ⟨sb, stepB, singleB, degreeB⟩ := singleton_step T V inside shapes b (subset inB)
  have different : sa ≠ sb := by
    intro same
    exact weak.1 (Finset.singleton_inj.mp
      (singleA.symm.trans ((congrArg Prod.snd same).trans singleB)))
  have finish (a b : M.Atom) (sa sb : Finset M.Atom × Finset M.Atom)
      (pairEq : pair = {a, b}) (weak : M.definition1216WeaklyDegeneratePair D a b)
      (later : sb ∈ T.steps) (singleA : sa.2 = {a}) (singleB : sb.2 = {b})
      (degree : M.pieceDegree sb.1 {b} b = 3 ∨ M.pieceDegree sb.1 {b} b = 4)
      (order : M.CutPrecedes (q1217StepsCutTree M T.steps) sa.2 sb.2)
      (disjoint : Disjoint sa.2 sb.1) :
      ∃ sc ∈ T.steps, ∃ x y : M.Atom,
        pair = {x, y} ∧ M.definition1216WeaklyDegeneratePair D x y ∧
        sc.2 = {y} ∧ x ∉ sc.1 ∧ M.pieceDegree sc.1 {y} y = 3 ∧ M.IsGoodPiece sc.1 sc.2 D := by
    have removed : a ∉ sb.1 := by
      intro alive
      exact Finset.disjoint_left.mp disjoint (singleA.symm ▸ Finset.mem_singleton_self a) alive
    have adjacent := M.ovAdjacent_symm weak.2.1
    have three := q1217_removed_neighbor_singleton_three top bottom sb.1 weak.2.2.2.1 adjacent removed degree
    obtain ⟨p, fixed, _⟩ := q1217_removed_neighbor_fixed_end sb.1 weak.2.2.2.1 adjacent removed
    have prior : M.PriorAtom D {b} a := by
      refine ⟨{a}, orders _ _ ?_, Finset.mem_singleton_self _⟩
      simpa only [singleA, singleB] using order
    refine ⟨sb, later, a, b, pairEq, weak, singleB, removed, three, ?_⟩
    rw [singleB]
    exact definition1216_isGoodPiece_of_weaklyDegeneratePair weak prior three fixed
  rcases q1217_tally_steps_compare T stepA stepB different with ⟨order, disjoint⟩ | ⟨order, disjoint⟩
  · exact finish a b sa sb pairEq.symm weak stepB singleA singleB degreeB order disjoint
  · exact finish b a sb sa (by simpa only [Finset.pair_comm] using pairEq.symm)
      (definition1216_weaklyDegeneratePair_symm weak) stepA singleB singleA degreeA order disjoint

end Boltzmann.HardSphere
