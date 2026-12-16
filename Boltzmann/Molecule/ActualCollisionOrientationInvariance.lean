module

public import Boltzmann.Molecule.ActualCollisionBranchPartialEquiv
public import Boltzmann.Molecule.Definition73LocalSwapCovariance

/-!
# Orientation independence of genuine actual two-line collisions

Locked source: arXiv:2408.07818v3, equation (1.14), Definitions 3.7--3.8,
Remark 3.24 and Appendix A, printed pages 6, 27--28, 33 and 186--188.
The ordered presentation of a genuine collision does not change its
physical event time or its full original-line update. Swapping the two
incoming phases negates both relative vectors; the actual strict-contact
domain is invariant. On this SAME domain, the genuine selector has the
same time, and the actual serial output swaps exactly its two slots.

Updating the SAME two distinct original lines in opposite orders therefore
gives the identical full phase tuple, including every complementary line.
This is source-restricted orientation independence, not a global claim
about arbitrary off-domain extensions. It supplies no canonical event
ordering, disjoint branch partition, selected-flow existence or L1 law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set

noncomputable section

/-- Swapping the original ordered phases preserves the literal existence
of a genuine strict incoming radius contact, with the SAME real time. -/
theorem definition73StrictIncomingContactDomain_swap_iff
    {d : ℕ} (epsilon : ℝ) (phases : PhasePoint d × PhasePoint d) :
    Prod.swap phases ∈ definition73StrictIncomingContactDomain epsilon ↔
      phases ∈ definition73StrictIncomingContactDomain epsilon := by
  have positionSwap : phases.2.1 - phases.1.1 = -(phases.1.1 - phases.2.1) := by abel
  have velocitySwap : phases.2.2 - phases.1.2 = -(phases.1.2 - phases.2.2) := by abel
  change (∃ time ∈ definition73IncomingTimes
      (phases.2.1 - phases.1.1) (phases.2.2 - phases.1.2),
      ‖phases.2.1 - phases.1.1 + time • (phases.2.2 - phases.1.2)‖ = epsilon) ↔ _
  simp only [positionSwap, velocitySwap, definition73IncomingTimes_neg_neg,
    smul_neg, ← neg_add, norm_neg]
  rfl

/-- On the actual contact domain, orientation does not change the genuine
selected time. No assertion about an off-domain selector value is needed. -/
theorem definition73ActualCollisionContactTime_swap_of_mem
    {d : ℕ} (epsilon : ℝ) {phases : PhasePoint d × PhasePoint d}
    (member : phases ∈ definition73StrictIncomingContactDomain epsilon) :
    definition73ActualCollisionContactTime epsilon (Prod.swap phases) =
      definition73ActualCollisionContactTime epsilon phases := by
  obtain ⟨incoming, contact⟩ := definition73ActualCollisionContactTime_spec epsilon member
  have positionSwap : phases.2.1 - phases.1.1 = -(phases.1.1 - phases.2.1) := by abel
  have velocitySwap : phases.2.2 - phases.1.2 = -(phases.1.2 - phases.2.2) := by abel
  apply definition73ActualCollisionContactTime_eq_of_contact epsilon (Prod.swap phases)
  · change _ ∈ definition73IncomingTimes
      (phases.2.1 - phases.1.1) (phases.2.2 - phases.1.2)
    rw [positionSwap, velocitySwap, definition73IncomingTimes_neg_neg]
    exact incoming
  · change ‖phases.2.1 - phases.1.1 +
        definition73ActualCollisionContactTime epsilon phases •
          (phases.2.2 - phases.1.2)‖ = epsilon
    simpa only [positionSwap, velocitySwap, smul_neg, ← neg_add, norm_neg] using contact

/-- The actual selected-time collision swaps its output slots under a
swap of its input slots, ON the genuine strict-contact domain. -/
theorem definition73ActualCollisionMap_swap_of_mem
    {d : ℕ} (epsilon : ℝ) {phases : PhasePoint d × PhasePoint d}
    (member : phases ∈ definition73StrictIncomingContactDomain epsilon) :
    definition73ActualCollisionMap epsilon (Prod.swap phases) =
      Prod.swap (definition73ActualCollisionMap epsilon phases) := by
  unfold definition73ActualCollisionMap
  rw [definition73ActualCollisionContactTime_swap_of_mem epsilon member]
  exact definition73SerialOutput_branchSwap .C epsilon
    (definition73ActualCollisionContactTime epsilon phases, phases)

/-- Opposite ordered presentations give the SAME literal update on the
full original line carrier, with every complementary line unchanged. -/
theorem definition73ActualTwoLineCollisionMap_swap_of_mem
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second : M.Line) (different : first ≠ second)
    {phases : Definition73LinePhaseConfiguration d M}
    (member : phases ∈ definition73ActualTwoLineCollisionDomain epsilon first second) :
    definition73ActualTwoLineCollisionMap epsilon second first phases =
      definition73ActualTwoLineCollisionMap epsilon first second phases := by
  have swapped : definition73ActualCollisionMap epsilon (phases second, phases first) =
      Prod.swap (definition73ActualCollisionMap epsilon (phases first, phases second)) :=
    definition73ActualCollisionMap_swap_of_mem epsilon member
  unfold definition73ActualTwoLineCollisionMap
  rw [swapped]
  apply Function.update_comm different.symm

end

end Boltzmann.Molecule
