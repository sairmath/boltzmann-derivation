import Boltzmann.HardSphere.HistoryOracleFirstLayerObstruction

/-!
# Every current semantic reduction view fails on a colliding first-band history

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, Footnote 6, and Definition 4.3, printed pages 27--30 and 35.
The complete Footnote-6 paragraph is retained as printed. This module
audits the CURRENT implementation; it does not reinterpret that paragraph.

The positive-layer certificate itself forces tau <= terminal, because
its first physical layer is one and its highest physical layer supplies
the LOWER endpoint of the current prescribed terminal band. Thus merely
removing the oracle's zero-index/zero-view equivalence cannot repair a
first-band history containing a genuine earlier collision: positive
semantic witnesses are impossible from their own band, and zero-layer
witnesses cannot erase that strict-past collision from the same history.

The final theorem is independent of any selected oracle or relation.
It applies to EVERY current view, but remains conditional on the supplied
actual admissible history and its strict-past collision. It constructs no
new history, reduction or partial first layer. It does not assert that the
paper is inconsistent or that an unlayered event graph cannot represent
these events. No existing definition is changed. Terminal collision germs
remain a separate issue: the obstruction here uses an earlier event.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PrescribedTopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

/-- Every CURRENT positive-layer reduction requires terminal time at least
tau, regardless of whether its atom carrier is empty. -/
theorem tau_le_terminal
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    tau ≤ terminal := by
  have highestPositive : (1 : ℝ≥0) ≤ (data.layers.bounds.ellHi : ℝ≥0) := by
    exact_mod_cast reduction.one_le_highestLayer
  have lower : tau ≤ (data.layers.bounds.ellHi : ℝ≥0) * tau := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right highestPositive
      (show 0 ≤ tau from zero_le)
  exact lower.trans reduction.terminal_in_band.1

end Boltzmann.Molecule.PrescribedTopologicalReduction

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

/-- A CURRENT positive-layer prescribed reduction cannot exist strictly
inside the first band, even with an arbitrary trajectory or molecule. -/
theorem not_nonempty_prescribedTopologicalReduction_of_lt_tau
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (beforeTau : terminal < tau) :
    ¬ Nonempty (PrescribedTopologicalReduction data epsilon gamma tau terminal) := by
  rintro ⟨reduction⟩
  exact (not_le_of_gt beforeTau) reduction.tau_le_terminal

/-- No CURRENT semantic view, zero or positive, can witness an actual
first-band history containing a strict-past collision. No oracle is used. -/
theorem not_nonempty_definition43HistoryReductionWitness_of_firstBandCollision
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {tau terminal time : ℝ≥0} (before : time < terminal)
    (beforeTau : terminal < tau)
    (collision : Boltzmann.HardSphere.CollisionAt epsilon gamma time)
    (view : Definition43CMoleculePrefixView N) :
    ¬ Nonempty (Definition43HistoryReductionWitness (tau := tau)
      (admissibleHistoryOfTrajectory gamma admissible terminal) view) := by
  cases view with
  | zeroLayer =>
      exact not_nonempty_definition43ZeroLayerHistoryWitness_of_strictPastCollision
        admissible before collision
  | positiveLayers positive =>
      rintro ⟨witness⟩
      cases witness with
      | positiveLayers _view _delta _admissibleDelta _historyEq reduction _labels =>
          exact not_nonempty_prescribedTopologicalReduction_of_lt_tau beforeTau
            ⟨reduction⟩

end Boltzmann.HardSphere
