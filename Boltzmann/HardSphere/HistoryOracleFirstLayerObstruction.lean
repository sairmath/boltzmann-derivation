import Boltzmann.HardSphere.TruncatedDynamics
import Boltzmann.Molecule.StrictPrefixCollisionLocality

/-!
# A first-band obstruction in the current history-reduction interface

Locked source: arXiv:2408.07818v3, Definitions 3.15--3.17,
Remark 3.16 and Footnote 6, printed pages 29--30; Definition 4.3,
printed page 35. The complete locked text of Footnote 6 uses the band
`[ell * tau, (ell + 1) * tau]` and says that the prefix has `ell` layers,
with its last layer ending at the actual terminal time. It does not
separately define the zero-layer implementation used by this repository.

The CURRENT oracle combines that closed band with an explicit equivalence
between layer index zero and the zeroLayer view. The CURRENT semantic
zeroLayer certificate requires no actual CLOSED collision occurrence.
Consequently, terminal < tau forces the selected view to be zeroLayer,
but a supplied actual strict-past collision rules out any semantic witness
for that view. Its ordered collision transfers to every equal closed
history by strict-prefix locality, regardless of the future extension.

This is a conditional obstruction for these precise existing interfaces,
not a claim that the paper is false. No actual colliding trajectory is
constructed or assumed to exist for arbitrary parameters. No convention,
core definition, partial-first-layer representation or oracle is repaired
here. In particular the arbitrary unresolved oracle itself is not proved
uninhabited: its semantic-soundness proposition is what is contradicted
by the supplied actual history. This obstruction uses a STRICT-PAST
collision and does not depend on the separate terminal-germ ambiguity.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The current closed-band and zero-view fields force every selected
history strictly before tau into zeroLayer, without a collision premise. -/
theorem SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle.selected_eq_zeroLayer_of_lt_tau
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (oracle : SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle d N epsilon tau)
    (terminal : ℝ≥0) (history : AdmissibleHistory d N epsilon terminal)
    (beforeTau : terminal < tau) :
    oracle.selected terminal history = .zeroLayer := by
  apply (oracle.selected_zeroLayer_iff terminal history).mpr
  by_contra nonzero
  have indexPositive : 1 ≤ (oracle.layerIndex terminal history).1 := by omega
  have oneLe : (1 : ℝ≥0) ≤ ((oracle.layerIndex terminal history).1 : ℝ≥0) := by
    exact_mod_cast indexPositive
  have tauLe : tau ≤ ((oracle.layerIndex terminal history).1 : ℝ≥0) * tau := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right oneLe (show 0 ≤ tau from zero_le)
  have band := oracle.selectedLayerIndex_mem_band terminal history
  exact (not_le_of_gt beforeTau) (tauLe.trans band.1)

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

/-- With an actual collision strictly before a terminal time in the first
band, the CURRENT selected oracle cannot satisfy its semantic-soundness
proposition. No terminal collision or future behavior is prescribed. -/
theorem not_definition43ReductionRelationSemanticallySound_of_firstBandCollision
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (oracle : SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle d N epsilon tau)
    {gamma : RawTrajectory d N} (admissible : AdmissibleTrajectory epsilon gamma)
    {terminal time : ℝ≥0} (before : time < terminal) (beforeTau : terminal < tau)
    (collision : Boltzmann.HardSphere.CollisionAt epsilon gamma time) :
    ¬ Definition43ReductionRelationSemanticallySound oracle := by
  intro sound
  let history := admissibleHistoryOfTrajectory gamma admissible terminal
  have witness := sound terminal history (oracle.selected terminal history)
    (oracle.selected_reduces terminal history)
  have selectedZero := oracle.selected_eq_zeroLayer_of_lt_tau terminal history beforeTau
  rw [selectedZero] at witness
  exact not_nonempty_definition43ZeroLayerHistoryWitness_of_strictPastCollision
    admissible before collision witness

end

end Boltzmann.HardSphere
