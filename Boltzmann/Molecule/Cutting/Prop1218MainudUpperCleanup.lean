module

public import Boltzmann.Molecule.Cutting.Prop1218MainudCleanupGeometry

/-!
# Actual finite upper degree-two cleanup in MAINUD (1)

Every current upper degree-two atom has a legal Two singleton cut and no
lower neighbour. Induction on the actual upper carrier executes these cuts
until none remain. The same original Run preserves all lower atoms, their
whole-state degrees and properness, while producing the no-top upper state
of degrees three/four required by the original next-anchor selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The literal MAINUD (1) execution stops when no current upper atom has
degree two. Source choices and the chronological singleton list are kept. -/
inductive proposition1218MainudUpperCleanupTrace (M : RawIncidence) :
    Finset M.Atom → Finset M.Atom → List (Finset M.Atom × Finset M.Atom) →
      Finset M.Atom → Finset M.Atom → Prop
  | nil {S A : Finset M.Atom} (terminal : ∀ a ∈ A, M.degreeIn S a ≠ 2) :
      proposition1218MainudUpperCleanupTrace M S A [] S A
  | cons {S A T B : Finset M.Atom} {rest : List (Finset M.Atom × Finset M.Atom)}
      {p : M.Atom} (member : p ∈ A) (two : M.degreeIn S p = 2)
      (tail : proposition1218MainudUpperCleanupTrace M (S \ {p}) (A \ {p}) rest T B) :
      proposition1218MainudUpperCleanupTrace M S A ((S, {p}) :: rest) T B

/-- Construct MAINUD's whole-state upper cleanup and its actual trace.
No terminal degree, cleanup Run or output-count certificate is a premise. -/
theorem p1218_mainud_upper_cleanup_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    ∃ R : M.proposition1217Run, R.start = U.state ∧
      M.proposition1218MainudUpperCleanupTrace U.state U.upper R.steps
        R.remaining (U.upper ∩ R.remaining) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ U.upper) ∧ R.fourCount = 0 ∧
      R.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 0 ∧
      (∀ q ∈ U.lower, M.degreeIn R.remaining q = M.degreeIn U.state q) ∧
      U.lower ∩ R.remaining = U.lower ∧
      M.proposition1218StageThreeOvProper hbond R.remaining U.lower ∧
      M.NoCTopFixedEndIn R.remaining (U.upper ∩ R.remaining) ∧
      ∀ p ∈ U.upper ∩ R.remaining, M.degreeIn R.remaining p = 3 ∨ M.degreeIn R.remaining p = 4 := by
  classical
  induction bound : U.upper.card using Nat.strong_induction_on generalizing U with
  | h size ih =>
      by_cases terminal : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2
      · let R := M.p1218_emptyRun U.state
        have lower : U.lower ∩ R.remaining = U.lower :=
          Finset.inter_eq_left.mpr (proposition1217_lower_subset_state U)
        have upper : U.upper ∩ R.remaining = U.upper :=
          Finset.inter_eq_left.mpr (proposition1217_upper_subset_state U)
        refine ⟨R, rfl, ?_, ?_, ?_, rfl, rfl, ?_, lower, proper, ?_, ?_⟩
        · rw [upper]
          exact .nil terminal
        · simp [R, p1218_emptyRun]
        · simp [R, p1218_emptyRun]
        · exact fun _ _ => rfl
        · rw [upper]
          exact noTop
        · intro p hp
          rw [upper] at hp
          have bounds := p1218_noTop_carrier_degree_bounds path acyclic regular top bottom
            (proposition1217_upper_subset_state U) noTop hp
          have notTwo := terminal p hp
          change M.degreeIn U.state p = 3 ∨ M.degreeIn U.state p = 4
          omega
      · have available : ∃ p ∈ U.upper, M.degreeIn U.state p = 2 := by
          by_contra absent
          apply terminal
          intro p hp two
          exact absent ⟨p, hp, two⟩
        obtain ⟨p, hp, two⟩ := available
        have avoid : ∀ a ∈ (∅ : Finset M.Atom),
            a ∉ M.proposition1218MainudX0 U ∪ M.proposition1218MainudX1 U := by simp
        have noBottom : M.NoCBottomFixedEndIn U.state ∅ := by
          intro port empty
          exact False.elim (Finset.notMem_empty _ empty)
        have noTopEmpty : M.NoCTopFixedEndIn U.state (U.upper \ ∅) := by
          simpa only [Finset.sdiff_empty] using noTop
        obtain ⟨H, hStart, hSteps, hRemaining, hShapes, hFour, hCount, hDegrees,
          hLower, hProper, hUpper, smaller⟩ :=
          p1218_mainud_upper_two_run path acyclic regular noTwo top bottom
            (Finset.Subset.refl U.state) (Finset.Subset.refl U.upper) (Finset.Subset.refl U.lower)
            noReverse proper avoid noBottom noTopEmpty hp two
        have hSubset : H.remaining ⊆ U.state := hStart ▸ p1218_remaining_subset H.start H.steps
        let V := U.restrict H.remaining hSubset
        have lower : V.lower = U.lower := hLower
        have upper : V.upper = U.upper \ {p} := hUpper
        have vProper : M.proposition1218StageThreeOvProper hbond V.state V.lower := by
          rw [lower]
          exact hProper
        have vNoReverse : ∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b := by
          intro a ha b hb
          exact noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        have vNoTop : M.NoCTopFixedEndIn V.state V.upper := by
          change M.NoCTopFixedEndIn H.remaining V.upper
          rw [hRemaining, upper]
          exact p1218_noTop_two_cut path acyclic regular noTwo top bottom
            (proposition1217_upper_subset_state U) noTop hp two
        obtain ⟨Q, qStart, qTrace, qShapes, qCuts, qFour, qCount, qDegrees, qLower,
          qProper, qNoTop, qTerminal⟩ :=
          ih V.upper.card (by change (U.upper ∩ H.remaining).card < _; omega) vProper vNoReverse vNoTop rfl
        have qStartH : Q.start = H.remaining := qStart
        have qSubset : Q.remaining ⊆ H.remaining := qStartH ▸ p1218_remaining_subset Q.start Q.steps
        have finalUpper : V.upper ∩ Q.remaining = U.upper ∩ Q.remaining := by
          change (U.upper ∩ H.remaining) ∩ Q.remaining = U.upper ∩ Q.remaining
          ext a
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qSubset h.2⟩, h.2⟩⟩
        rw [lower] at qDegrees qLower qProper
        rw [finalUpper] at qTrace qNoTop qTerminal
        change M.proposition1218MainudUpperCleanupTrace H.remaining V.upper Q.steps Q.remaining
          (U.upper ∩ Q.remaining) at qTrace
        rw [hRemaining, upper] at qTrace
        let R := H.appendRun Q qStartH
        have remaining : R.remaining = Q.remaining := H.appendRun_remaining Q qStartH
        refine ⟨R, hStart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change M.proposition1218MainudUpperCleanupTrace U.state U.upper
            (H.steps ++ Q.steps) R.remaining (U.upper ∩ R.remaining)
          rw [hSteps, remaining]
          exact .cons hp two qTrace
        · intro sa member
          exact (List.mem_append.mp member).elim (hShapes sa) (qShapes sa)
        · intro sa member
          rcases List.mem_append.mp member with head | tail
          · rw [hSteps] at head
            have same := List.mem_singleton.mp head
            subst sa
            exact Finset.singleton_subset_iff.mpr hp
          · exact (qCuts sa tail).trans Finset.inter_subset_left
        · change (H.appendRun Q qStartH).fourCount = 0
          rw [proposition1217Run.appendRun_fourCount, hFour, qFour, Nat.zero_add]
        · change (H.steps ++ Q.steps).countP _ = 0
          rw [List.countP_append, hCount, qCount, Nat.zero_add]
        · intro a ha
          rw [remaining]
          exact (qDegrees a ha).trans (hDegrees a ha)
        · rw [remaining]
          exact qLower
        · rw [remaining]
          exact qProper
        · rw [remaining]
          exact qNoTop
        · rw [remaining]
          exact qTerminal

end Boltzmann.Molecule.RawIncidence
