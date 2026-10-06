module

public import Boltzmann.Molecule.Cutting.ToyThreeCompCleanup
public import Boltzmann.Molecule.Cutting.ToyThreeCompSelection
public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialForestGain

/-!
# Section 11: one complete 3COMPUP loop and its actual gain

A selected two-mark sweep, its degree-two cleanup, all one-mark component
sweeps, and the return to selection are executed in the printed order.
The potential drop is paid by the actual outputs of this complete loop.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- **Definition 11.17 and equation (11.11), one complete loop.** The next
state has exactly the retained carrier and strictly fewer atoms. -/
theorem toyThreeComp_loop_gain_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (S : Finset M.Atom) (hS : S.Nonempty)
    (hnoTop : M.NoCTopFixedEndIn S S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hcomponents : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    ∃ steps T, M.ToyThreeCompRun (M.toyThreeCompInitial S) steps (M.toyThreeCompInitial T) ∧
      T ⊆ S ∧ T.card < S.card ∧ M.NoCTopFixedEndIn T T ∧
      (∀ n ∈ T, M.degreeIn T n = 3 ∨ M.degreeIn T n = 4) ∧
      (∀ c : M.BondComponent T, 2 ≤ (M.toyBondComponentAtoms T c ∩ M.toyDegreeThreeAtoms T).card) ∧
      (∀ entry ∈ steps, entry.2.Nonempty → M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 ∧
      M.toyComponentPotential S - M.toyComponentPotential T ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  obtain ⟨A, hAbottom, hAconn, htwo⟩ :=
    M.toyThreeComp_select_region_exists hpath hacyclic hC htop hS hnoTop hdegree hcomponents
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
  have haA := (Finset.mem_inter.mp ha).1
  have hA : A.Nonempty := ⟨a, haA⟩
  obtain ⟨core, mid, hcore, hmidRem, hmidStage, hmidFocus, hmidTop, hcoreElem, hcoreFour, hgain⟩ :=
    M.toyThreeComp_closure_gain_exists hpath hacyclic hC htop hbottom h104 hconn
      S A hnoTop hAbottom hforest hAconn htwo hdegree
  have hmidSub : mid.up.remaining ⊆ S := hmidRem ▸ Finset.sdiff_subset
  have hmidForest := M.toy_bondSimpleGraph_acyclic_of_subset hmidSub hforest
  have hmidDeg : ∀ n ∈ mid.up.remaining,
      M.degreeIn mid.up.remaining n = 3 ∨ M.degreeIn mid.up.remaining n = 4 := by
    rw [hmidRem]
    exact fun _ hn => M.toyThreeClosure_remaining_degrees hpath hacyclic hC h104
      hAbottom.1 hforest hA hAconn hdegree hn
  have hmidPos : ∀ c : M.BondComponent mid.up.remaining,
      0 < (M.toyBondComponentAtoms mid.up.remaining c ∩ M.toyDegreeThreeAtoms mid.up.remaining).card := by
    rw [hmidRem]
    intro c
    exact M.toyThreeClosure_components_have_mark hpath hacyclic hC h104
      hAbottom.1 hforest hA hAconn hdegree hcomponents c
  obtain ⟨cleanup, after, hcleanup, hafterRem, hafterStage, hafterFocus, hafterTop,
      hafterDeg, hafterTwo, hcleanupElem, hcleanupFour⟩ :=
    M.toyThreeComp_cleanup_ones_exists hpath hacyclic hC htop hbottom h104 hconn
      mid hmidStage hmidFocus hmidTop hmidForest hmidDeg hmidPos
  have hfinish : M.ToyThreeCompStep after ∅ (M.toyThreeCompInitial after.up.remaining) := by
    apply ToyThreeCompStep.finishCleanup hafterStage hafterFocus
    · intro n hn
      rcases hafterDeg n hn with h3 | h4 <;> omega
    · intro c
      have ht := hafterTwo c
      omega
  let steps := core ++ cleanup ++ [(after, ∅)]
  have hrun : M.ToyThreeCompRun (M.toyThreeCompInitial S) steps
      (M.toyThreeCompInitial after.up.remaining) :=
    (hcore.append hcleanup).append (ToyThreeCompRun.cons hfinish (ToyThreeCompRun.nil _))
  have hafterMid : after.up.remaining ⊆ mid.up.remaining :=
    hafterRem ▸ M.toySelectedComponentAtoms_subset _ _
  have hafterS := hafterMid.trans hmidSub
  have hnotAfter : a ∉ after.up.remaining := by
    intro haAfter
    have hamid := hafterMid haAfter
    rw [hmidRem] at hamid
    exact (Finset.mem_sdiff.mp hamid).2 (M.toyThreeClosure_contains S A haA)
  have hlt : after.up.remaining.card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hafterS, fun heq => hnotAfter (heq.symm ▸ hAbottom.1 haA)⟩)
  have hnotFour : ∀ R : Finset M.Atom, ¬ M.PieceIsFour R ∅ := by
    intro R h
    have hc := M.card_eq_one_of_pieceIsFour h
    simp only [Finset.card_empty] at hc
    omega
  have hnot33 : ∀ R : Finset M.Atom, ¬ M.PieceIsThirtyThree R ∅ := by
    intro R h
    have hc := M.card_eq_two_of_pieceIsThirtyThree h
    simp only [Finset.card_empty] at hc
    omega
  have hcount33 : M.toyUpCount M.PieceIsThirtyThree (core.map fun e => (e.1.up, e.2)) ≤
      M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) := by
    simp only [steps, List.map_append, toyUpCount, List.filter_append, List.length_append]
    omega
  have hpotential := M.toy_equation1115_potential_forest hpath hacyclic hC h104 hAbottom.1
    hforest hA hAconn hdegree hcomponents
  have hpay := hpotential.trans ((toy_equation1115_numeric _).trans hgain)
  rw [← hmidRem, ← hafterRem] at hpay
  refine ⟨steps, after.up.remaining, hrun, hafterS, hlt, hafterTop, hafterDeg, hafterTwo, ?_, ?_, ?_⟩
  · intro entry he hne
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hcoreElem entry he hne
      · exact hcleanupElem entry he hne
    · have heq : entry = (after, ∅) := List.mem_singleton.mp he
      subst entry
      exact False.elim (Finset.not_nonempty_empty hne)
  · simp only [steps, List.map_append, toyUpCount, List.filter_append, List.length_append,
      List.map_cons, List.map_nil, List.filter_cons, hnotFour, decide_false,
      Bool.false_eq_true, reduceIte, List.filter_nil, List.length_nil, Nat.add_zero]
    change M.toyUpCount M.PieceIsFour (core.map fun e => (e.1.up, e.2)) +
      M.toyUpCount M.PieceIsFour (cleanup.map fun e => (e.1.up, e.2)) = 0
    rw [hcoreFour, hcleanupFour, Nat.zero_add]
  · exact hpay.trans (by exact_mod_cast hcount33)

end Boltzmann.Molecule.RawIncidence
