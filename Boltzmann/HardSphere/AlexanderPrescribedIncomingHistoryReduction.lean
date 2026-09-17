import Boltzmann.HardSphere.AlexanderIncomingContinuationCertificate
import Boltzmann.HardSphere.AlexanderPrescribedObservationView
import Boltzmann.HardSphere.AlexanderTruncatedHistoryWindow

/-!
# Prescribed reduction of the ENTIRE incoming history at its own endpoint

The actual finite incoming history constructs an admissible extension that
does not perform a terminal reflection. Its unchanged physical word extends
to `T+1` and constructs the existing reduction at `T` itself. Full closed
history equality is retained, not just equality of event sets or counts.

All positive bands, including their exact lower boundaries, are covered
with the original duration. No first-band zero-layer oracle, uniqueness of
source layer/link choices or printed governing-rule equivalence is asserted.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix
open scoped NNReal

/-- Construct a genuine prescribed C-reduction at the ORIGINAL incoming
terminal time, using an actual admissible extension of the WHOLE supplied
history. Finiteness, extension, word, parse, events and maximal-piece maps
are all derived; no reduction or semantic soundness oracle is a premise. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_incomingHistoryReduction
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (ell : ℕ) (positive : 1 ≤ ell)
    (tau T : ℝ≥0) (duration : 0 < tau) (band : InPrescribedLayerBand ell tau T) :
    ∃ (stopped : ModifiedDynamicsCertificate ε
          (alexanderIncomingStoppedGoverningProperty
            (alexanderPrescribedHistoryGoverningProperty data labels) T) Z)
        (word : List (AlexanderBackwardPair data.incidence.lineCount))
        (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε stopped.trajectory (T + 1) word)
        (parsed : AlexanderPrescribedWordParse data labels word completed),
      TrajectoryPrefixEquivalent T stopped.trajectory certificate.trajectory ∧
      collisionTimes ε stopped.trajectory = collisionTimes ε certificate.trajectory ∩ Iio T ∧
      (observationMolecule actual parsed source ell positive tau).IsCMolecule ∧
      Nonempty (AtomSubmoleculeRealization data
        (observationMolecule actual parsed source ell positive tau) completed) ∧
      Nonempty (PrescribedTopologicalReduction
        (observationMolecule actual parsed source ell positive tau) ε stopped.trajectory tau T) ∧
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers (observationPrefixView actual parsed source ell positive tau))) := by
  have positiveIndex : 0 < (ell : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one positive)
  have positiveTime : 0 < T := (mul_pos positiveIndex duration).trans_le band.1
  obtain ⟨stopped, history, carrier⟩ := certificate.exists_incomingFreeContinuation positiveTime
    (certificate.parsedPrescribedCollisionCount_le_without_exceptionalPremise.1.inter_of_left (Iio T))
  obtain ⟨word, completed, incoming, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix T
  have eventBefore (t : ℝ≥0) (event : Boltzmann.HardSphere.CollisionAt ε stopped.trajectory t) :
      t < T := by
    have member : t ∈ collisionTimes ε stopped.trajectory := event
    rw [carrier] at member
    exact member.2
  have after : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  have actual : ActualBackwardCollisionWord ε stopped.trajectory (T + 1) word :=
    (incoming.of_prefixEquivalent history.symm).extendObservation after.le
      (fun t left _right event => (not_lt_of_ge left) (eventBefore t event))
  have exactLaw : ∀ t, Boltzmann.HardSphere.CollisionAt ε stopped.trajectory t →
      (t < T + 1 ↔ t ≤ T) := by
    intro t event
    exact ⟨fun _ => (eventBefore t event).le, fun _ => (eventBefore t event).trans after⟩
  let reduction := observationPrescribedReduction stopped actual parsed source ell positive tau exactLaw
    after duration band
  exact ⟨stopped, word, completed, actual, parsed, history, carrier,
    observationMolecule_isCMolecule actual parsed source ell positive tau,
    ⟨observationRealization actual parsed source ell positive tau⟩,
    ⟨reduction⟩,
    ⟨Definition43HistoryReductionWitness.positiveLayers
      (observationPrefixView actual parsed source ell positive tau) stopped.trajectory stopped.admissible
      history reduction (observationPrescribedReduction_particleLabelAgreement
        stopped actual parsed source ell positive tau exactLaw after duration band)⟩⟩

/-- The unchanged semantic history-reduction interface is inhabited for
every actual parsed-prescribed positive-band history, including a terminal
collision or an exact positive-band lower boundary. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_positiveHistoryWitness
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (ell : ℕ) (positive : 1 ≤ ell)
    (tau T : ℝ≥0) (duration : 0 < tau) (band : InPrescribedLayerBand ell tau T) :
    ∃ view : Definition43PositiveCMoleculePrefixView data.incidence.lineCount,
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers view)) := by
  obtain ⟨_stopped, _word, _completed, actual, parsed, _history, _carrier,
      _allC, _realization, _reduction, witness⟩ :=
    certificate.parsedPrescribed_exists_incomingHistoryReduction source ell positive tau T duration band
  exact ⟨observationPrefixView actual parsed source ell positive tau, witness⟩

end Boltzmann.HardSphere
