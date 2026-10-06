module

public import Boltzmann.HardSphere.TruncatedDynamics
public import Boltzmann.Molecule.StrictPrefixCollisionLocality

/-!
# Corrected first-layer selection and genuine zero-history exclusion

After the author's Footnote-6 correction, every positive query through tau
has index one. The historical path is retained for existing imports. The
old before-tau-implies-zero and resulting unsoundness claims are retired.
The strict-past collision locality proof below is independent of that
mistake and is retained verbatim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The actual oracle's physical index is one throughout the positive first band. -/
theorem SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle.selectedLayerIndex_eq_one_of_firstBand
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (oracle : SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle d N epsilon tau)
    (terminal : ℝ≥0) (history : AdmissibleHistory d N epsilon terminal)
    (positive : 0 < terminal) (bounded : terminal ≤ tau) :
    (oracle.layerIndex terminal history).1 = 1 :=
  (oracle.selectedLayerIndex_mem_band terminal history).index_eq_one positive bounded

/-- A positive history cannot select the zero-time view. This does not
assume or establish semantic soundness of the unresolved relation. -/
theorem SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle.selected_ne_zeroLayer_of_pos
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (oracle : SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle d N epsilon tau)
    (terminal : ℝ≥0) (history : AdmissibleHistory d N epsilon terminal)
    (positive : 0 < terminal) :
    oracle.selected terminal history ≠ .zeroLayer := by
  intro zero
  have indexZero := (oracle.selected_zeroLayer_iff terminal history).mp zero
  have timeZero := (oracle.selectedLayerIndex_mem_band terminal history).index_eq_zero_iff.mp indexZero
  exact (ne_of_gt positive) timeZero

/-- A genuine strict-past collision cannot be erased by choosing another
admissible extension of the SAME closed history for a zero-layer witness. -/
theorem not_nonempty_definition43ZeroLayerHistoryWitness_of_strictPastCollision
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {tau terminal time : ℝ≥0} (before : time < terminal)
    (collision : Boltzmann.HardSphere.CollisionAt epsilon gamma time) :
    ¬ Nonempty (Definition43HistoryReductionWitness (tau := tau)
      (admissibleHistoryOfTrajectory gamma admissible terminal)
      (.zeroLayer : Definition43CMoleculePrefixView N)) := by
  rintro ⟨witness⟩
  cases witness with
  | zeroLayer delta _admissibleDelta historyEq reduction =>
      have historyAgreement : TrajectoryPrefixEquivalent terminal delta gamma := historyEq
      obtain ⟨first, second, normal, actual⟩ := collision
      have transported : CollisionAtPair epsilon delta time first second normal :=
        (historyAgreement.collisionAtPair_iff_of_lt before epsilon first second normal).mpr actual
      exact reduction.noCollision.false
        ⟨time, ⟨zero_le, before.le⟩, first, second, normal, transported⟩


end

end Boltzmann.HardSphere
