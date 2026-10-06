module

public import Boltzmann.Estimates.Prop1217OriginalWeakPairCharge

/-!
# Original weak-pair counting on the same actual tally

Charge every unordered original weak pair to its actual later good Three
step. Equal steps have equal singleton atoms; the proved uniqueness of a
removed original C-neighbor then identifies the other atoms and hence the
unordered pairs. Thus the charge is injective, rather than assuming a
fibre bound. Together with the original weak atom injection, this bounds
the full original weak count by twice this same tally's good count.

The original D's faithfulness to this actual tree remains explicit. This
conditional counting lemma does not close that source-history obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Distinct original weak pairs have distinct later good steps: a Three
has only one removed C-neighbor. No matching subset or fibre bound is used. -/
theorem q1217_original_weak_pair_count_le_good
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally) (V : Finset M.Atom)
    (inside : V ⊆ T.start) (shapes : q1215SingletonsOn M T.steps V)
    (orders : D.OrdersBy (q1217StepsCutTree M T.steps)) :
    (M.definition1216WeaklyDegeneratePairs D V).card ≤ T.goodCount D := by
  classical
  let pairs := M.definition1216WeaklyDegeneratePairs D V
  have witness (pair : Finset M.Atom) (member : pair ∈ pairs) :=
    q1217_original_weak_pair_charge top bottom D T V inside shapes orders pair member
  let step (pair : Finset M.Atom) :=
    if member : pair ∈ pairs then Classical.choose (witness pair member) else (∅, ∅)
  have facts (pair : Finset M.Atom) (member : pair ∈ pairs) :
      step pair ∈ T.steps ∧ ∃ a b : M.Atom,
        pair = {a, b} ∧ M.definition1216WeaklyDegeneratePair D a b ∧
        (step pair).2 = {b} ∧ a ∉ (step pair).1 ∧
        M.pieceDegree (step pair).1 {b} b = 3 ∧ M.IsGoodPiece (step pair).1 (step pair).2 D := by
    simpa only [step, dite_eq_left member] using Classical.choose_spec (witness pair member)
  have injective : Set.InjOn step (pairs : Set (Finset M.Atom)) := by
    intro pair member other inOther equal
    obtain ⟨_, a, b, pairEq, weak, single, removed, degree, _⟩ := facts pair member
    obtain ⟨_, c, e, otherEq, weakOther, singleOther, removedOther, _, _⟩ := facts other inOther
    have laterEq : b = e := Finset.singleton_inj.mp
      (single.symm.trans ((congrArg Prod.snd equal).trans singleOther))
    subst e
    have earlierEq : a = c := q1217_removed_c_neighbors_unique_at_three path top bottom
      (step pair).1 weak.2.2.2.1 weak.2.2.1 weakOther.2.2.1 degree
      (M.ovAdjacent_symm weak.2.1) (M.ovAdjacent_symm weakOther.2.1) removed
      (by simpa only [equal] using removedOther)
    subst c
    exact pairEq.trans otherEq.symm
  have good (pair : Finset M.Atom) (member : pair ∈ pairs) :
      M.IsGoodPiece (step pair).1 (step pair).2 D := by
    obtain ⟨_, a, b, _, _, _, _, _, isGood⟩ := facts pair member
    exact isGood
  have count : (pairs.image step).card ≤ T.goodCount D := by
    apply q1217_card_le_goodCount (R := T.toproposition1217Run)
    · intro sa member
      obtain ⟨pair, inPairs, rfl⟩ := Finset.mem_image.mp member
      exact (facts pair inPairs).1
    · intro sa member
      obtain ⟨pair, inPairs, rfl⟩ := Finset.mem_image.mp member
      exact good pair inPairs
  exact (Finset.card_image_of_injOn injective).symm.trans_le count

/-- The entire original weak count, including all unordered pairs, is
paid by at most two charges per good step of this same tally. -/
theorem q1217_original_weak_count_le_twice_good
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally) (V : Finset M.Atom)
    (inside : V ⊆ T.start) (shapes : q1215SingletonsOn M T.steps V)
    (orders : D.OrdersBy (q1217StepsCutTree M T.steps)) :
    M.definition1216WeakDegeneracyCount D V ≤ 2 * T.goodCount D := by
  have atoms := q1217_original_weak_atom_count_le_good path acyclic top bottom D T V inside shapes
  have pairs := q1217_original_weak_pair_count_le_good path top bottom D T V inside shapes orders
  unfold definition1216WeakDegeneracyCount
  omega

end Boltzmann.HardSphere
