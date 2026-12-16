module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRemoteCapacity
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRestoredSigma

/-!
# Contact weights on the original recorded region prefix

Each contact keeps its complete whole-state and cut record. The original
Run has no repeated records, so summing over its finite set of records is
the same as counting the original list. The source capacity at a record is
twice the number of its cut atoms in the original selected region A.

A 33A cut contributes at most two units, with two further units allowed
when both atoms lie in A. An exceptional singleton is an actual Two piece
inside A: its source action supplies the shape, and whole-state degree two
excludes the Three alternative. The old-four requirement stays part of the
exception predicate and is not added to the counter of all Two pieces in A.

The public cycle bounds read the existing contacts and prefix directly.
They neither choose new contacts nor request a capacity certificate from
the caller. In particular, a legal internal pair can still carry three
contacts; no individual pair capacity two is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An exceptional source event has the actual Two shape and lies in A.
Degree two alone is not substituted for the source shape witness. -/
theorem p1218_regionAction_remoteException_two
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S L A T B : Finset M.Atom}
    (action : M.proposition1218StageTwoRegionAction L A T B)
    (exception : M.proposition1218StageTwoRemoteException S A T B) :
    M.PieceIsTwo T B ∧ B ⊆ A := by
  have inside : B ⊆ A := by
    obtain ⟨a, member, equal, _, _⟩ := exception
    rw [equal]
    exact Finset.singleton_subset_iff.mpr member
  refine ⟨?_, inside⟩
  cases action with
  | @single m _ _ _ _ shape =>
      rcases shape with two | three
      · exact two
      · obtain ⟨a, _, equal, _, twoDegree⟩ := exception
        have same : a = m := (Finset.singleton_inj.mp equal).symm
        subst a
        obtain ⟨n, equal, threeDegree⟩ := three
        have same : n = m := (Finset.singleton_inj.mp equal).symm
        subst n
        have currentThree : M.degreeIn T m = 3 := by
          simpa only [M.pieceDegree_singleton hpath hreg] using threeDegree
        omega
  | pair _ _ _ _ _ _ _ shape =>
      exact False.elim (p1218_remoteException_not_pair exception shape)
  | cleanup _ _ shape => exact shape

/-- A predicate sum over the same distinct records equals its list count. -/
private theorem p1218_contact_indicator_sum
    (R : M.proposition1217Run)
    (P : Finset M.Atom × Finset M.Atom → Prop) [DecidablePred P] :
    (∑ sa ∈ R.steps.toFinset, if P sa then 1 else 0 : ℕ) =
      R.steps.countP (fun sa => decide (P sa)) := by
  have counted (l : List (Finset M.Atom × Finset M.Atom)) :
      (l.map (fun sa => (if P sa then 1 else 0 : ℕ))).sum =
        l.countP (fun sa => decide (P sa)) := by
    induction l with
    | nil => simp
    | cons sa rest ih =>
        by_cases selected : P sa
        · simp [selected, ih, Nat.add_comm]
        · simp [selected, ih]
  exact (List.sum_toFinset _ R.steps_nodup).trans (counted R.steps)

/-- A two-atom cut has at most one selected atom unless both are selected. -/
private theorem p1218_pair_region_card_le
    {T A B : Finset M.Atom} (pair : M.PieceIsThirtyThreeA T B) :
    (B ∩ A).card ≤ 1 + if B ⊆ A then 1 else 0 := by
  have card : B.card = 2 := M.card_eq_two_of_pieceIsThirtyThree pair.1
  by_cases inside : B ⊆ A
  · simp [Finset.inter_eq_left.mpr inside, card, inside]
  · have proper : B ∩ A ⊂ B := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left,
        fun equal => inside (Finset.inter_eq_left.mp equal)⟩
    have smaller := Finset.card_lt_card proper
    rw [ite_eq_right inside]
    omega

/-- Pure aggregation of a capacity on this same assignment and step list. -/
theorem p1218_pairContactWeight_le_of_capacity
    {ι : Type*} [Fintype ι] (A : Finset M.Atom)
    (R : M.proposition1217Run)
    (events : ι → Finset M.Atom × Finset M.Atom)
    (capacity : ∀ sa ∈ R.steps,
      proposition1218StageTwoContactWeight events sa ≤ 2 * (sa.2 ∩ A).card) :
    M.proposition1218StageTwoPairContactWeight R events ≤
      2 * (R.thirtyThreeACount + M.proposition1218StageTwoInternalPairCount A R) := by
  unfold proposition1218StageTwoPairContactWeight
  calc
    (∑ sa ∈ R.steps.toFinset,
        if M.PieceIsThirtyThreeA sa.1 sa.2 then
          proposition1218StageTwoContactWeight events sa else 0) ≤
        ∑ sa ∈ R.steps.toFinset,
          2 * ((if M.PieceIsThirtyThreeA sa.1 sa.2 then 1 else 0) +
            (if M.PieceIsThirtyThreeA sa.1 sa.2 ∧ sa.2 ⊆ A then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro sa member
      by_cases pair : M.PieceIsThirtyThreeA sa.1 sa.2
      · have bound := (capacity sa (List.mem_toFinset.mp member)).trans
          (Nat.mul_le_mul_left 2 (p1218_pair_region_card_le (A := A) pair))
        by_cases inside : sa.2 ⊆ A
        · simpa [pair, inside] using bound
        · simpa [pair, inside] using bound
      · simp [pair]
    _ = 2 * (R.thirtyThreeACount +
        M.proposition1218StageTwoInternalPairCount A R) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        p1218_contact_indicator_sum R (fun sa => M.PieceIsThirtyThreeA sa.1 sa.2),
        p1218_contact_indicator_sum R
          (fun sa => M.PieceIsThirtyThreeA sa.1 sa.2 ∧ sa.2 ⊆ A)]
      rfl

/-- Exceptional weight is bounded by all actual Two records inside A,
without restricting that counter to atoms of old degree four. -/
theorem p1218_exceptionContactWeight_le_of_capacity
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {ι : Type*} [Fintype ι] (S L A : Finset M.Atom)
    (R : M.proposition1217Run)
    (events : ι → Finset M.Atom × Finset M.Atom)
    (actions : ∀ sa ∈ R.steps,
      M.proposition1218StageTwoRegionAction L A sa.1 sa.2)
    (capacity : ∀ sa ∈ R.steps,
      proposition1218StageTwoContactWeight events sa ≤ 2 * (sa.2 ∩ A).card) :
    M.proposition1218StageTwoExceptionContactWeight S A R events ≤
      2 * M.proposition1218StageTwoRegionTwoCount A R := by
  unfold proposition1218StageTwoExceptionContactWeight
  calc
    (∑ sa ∈ R.steps.toFinset,
        if M.proposition1218StageTwoRemoteException S A sa.1 sa.2 then
          proposition1218StageTwoContactWeight events sa else 0) ≤
        ∑ sa ∈ R.steps.toFinset,
          2 * (if M.PieceIsTwo sa.1 sa.2 ∧ sa.2 ⊆ A then 1 else 0) := by
      apply Finset.sum_le_sum
      intro sa member
      by_cases exception : M.proposition1218StageTwoRemoteException S A sa.1 sa.2
      · have actual := p1218_regionAction_remoteException_two hpath hreg
          (actions sa (List.mem_toFinset.mp member)) exception
        have card : (sa.2 ∩ A).card = 1 := by
          rw [Finset.inter_eq_left.mpr actual.2]
          obtain ⟨a, _, equal, _, _⟩ := exception
          rw [equal, Finset.card_singleton]
        simpa only [ite_eq_left exception, ite_eq_left actual, card, Nat.mul_one] using
          capacity sa (List.mem_toFinset.mp member)
      · simp only [ite_eq_right exception]
        exact Nat.zero_le _
    _ = 2 * M.proposition1218StageTwoRegionTwoCount A R := by
      rw [← Finset.mul_sum,
        p1218_contact_indicator_sum R (fun sa => M.PieceIsTwo sa.1 sa.2 ∧ sa.2 ⊆ A)]
      rfl

/-- The existing contact assignment has pair weight at most twice the
actual pair count plus twice the count of pairs wholly inside A. -/
theorem p1218_cycleRemoteCharge_pairWeight_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    M.proposition1218StageTwoPairContactWeight data.preSingle
        (fun c => (data.contacts c).cut) ≤
      2 * (data.preSingle.thirtyThreeACount +
        M.proposition1218StageTwoInternalPairCount data.region data.preSingle) := by
  exact p1218_pairContactWeight_le_of_capacity data.region data.preSingle
    (fun c => (data.contacts c).cut) (fun sa _ =>
      p1218_cycleRemoteCharge_contactWeight_le hpath hreg hbottom hnoTwo hbond
        forest hno data ready sa)

/-- The existing exceptional contacts are paid for by the actual Two
pieces inside A in that same original prefix. -/
theorem p1218_cycleRemoteCharge_exceptionWeight_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    M.proposition1218StageTwoExceptionContactWeight S data.region data.preSingle
        (fun c => (data.contacts c).cut) ≤
      2 * M.proposition1218StageTwoRegionTwoCount data.region data.preSingle := by
  exact p1218_exceptionContactWeight_le_of_capacity hpath hreg S (U.lower ∩ S)
    data.region data.preSingle (fun c => (data.contacts c).cut) data.actions
    (fun sa _ => p1218_cycleRemoteCharge_contactWeight_le hpath hreg hbottom
      hnoTwo hbond forest hno data ready sa)

/-- The two classified weights use the same records and the same
assignment; their sum is controlled by the three original list counters. -/
theorem p1218_cycleRemoteCharge_weights_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    M.proposition1218StageTwoPairContactWeight data.preSingle
        (fun c => (data.contacts c).cut) +
      M.proposition1218StageTwoExceptionContactWeight S data.region data.preSingle
        (fun c => (data.contacts c).cut) ≤
      2 * (data.preSingle.thirtyThreeACount +
        M.proposition1218StageTwoInternalPairCount data.region data.preSingle +
        M.proposition1218StageTwoRegionTwoCount data.region data.preSingle) := by
  have pairs := p1218_cycleRemoteCharge_pairWeight_le hpath hreg hbottom hnoTwo
    hbond forest hno data ready
  have exceptions := p1218_cycleRemoteCharge_exceptionWeight_le hpath hreg hbottom
    hnoTwo hbond forest hno data ready
  omega

end Boltzmann.Molecule.RawIncidence
