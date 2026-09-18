import Boltzmann.HardSphere.AlexanderObservationGate
import Boltzmann.HardSphere.AlexanderFiniteIncomingReduction

/-!
# Constructed source gates for the original incoming physical history

The SAME positive view supplies a genuine existing history-reduction
witness and the exact source particle-count gate, for every queried pair
and every pair of truncation thresholds. Its source and parse are constructed
from the actual finite word. The stopped continuation preserves the WHOLE
original closed history and excludes its terminal outgoing reflection.

The final predicate uses the ORIGINAL history, duration, positive layer
count and terminal. No later observation of the original path, terminal
collision freedom, source reduction, parse or gate-soundness premise is
assumed. The concrete truncated theorem also derives incoming finiteness.
This does not identify the printed atom-count alternative or validate the
zero-layer first-band interface.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
open scoped NNReal

namespace Boltzmann.HardSphere

open Set Boltzmann.Molecule

/-- One constructed positive reduction of the whole incoming history
realizes the source particle-count predicate for ALL thresholds and unordered
pairs. Every source, parse, label and gate correspondence is derived; only
finite STRICT incoming collisions remain an explicit trajectory hypothesis. -/
theorem ModifiedDynamicsCertificate.finiteIncoming_exists_positiveHistoryGate
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    {T : ℝ≥0} (finite : (collisionTimes ε certificate.trajectory ∩ Iio T).Finite)
    (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0) (duration : 0 < tau)
    (band : InPrescribedLayerBand ell tau T) :
    ∃ view : Definition43PositiveCMoleculePrefixView N,
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers view)) ∧
      ∀ (Lambda Gamma : ℕ) (pair : DistinctParticlePair N),
        Definition43ClusterGate .particleLineCount Lambda Gamma (.positiveLayers view) pair ↔
          alexanderTruncatedHistoryGoverningProperty Lambda Gamma T (certificate.history T) pair = true := by
  have positiveIndex : 0 < (ell : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one positive)
  have positiveTime : 0 < T := (mul_pos positiveIndex duration).trans_le band.1
  obtain ⟨stopped, history, carrier⟩ := certificate.exists_incomingFreeContinuation positiveTime finite
  have allFinite : (collisionTimes ε stopped.trajectory).Finite := by rwa [carrier]
  obtain ⟨word, actual, _length⟩ := exists_actualBackwardCollisionWord_of_finite (T + 1)
    (allFinite.inter_of_left (Iio (T + 1)))
  let source : MoleculeData := AlexanderWordIncidence.observationMolecule actual ell positive tau
  have sourceWellFormed : source.WellFormed :=
    AlexanderWordIncidence.observationMoleculeWellFormed actual ell positive tau
  have parsed : AlexanderPrescribedWordParse source (AlexanderWordIncidence.lineLabels word)
      word Finset.univ := AlexanderWordIncidence.selfParse word actual ell positive tau
  have eventBefore (t : ℝ≥0) (event : Boltzmann.HardSphere.CollisionAt ε stopped.trajectory t) : t < T := by
    have member : t ∈ collisionTimes ε stopped.trajectory := event
    rw [carrier] at member
    exact member.2
  have after : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  have exactLaw : ∀ t, Boltzmann.HardSphere.CollisionAt ε stopped.trajectory t → (t < T + 1 ↔ t ≤ T) := by
    intro t event
    exact ⟨fun _ => (eventBefore t event).le, fun _ => (eventBefore t event).trans after⟩
  have terminalFree : ¬ Boltzmann.HardSphere.CollisionAt ε stopped.trajectory T :=
    fun event => (lt_irrefl T) (eventBefore T event)
  let view : Definition43PositiveCMoleculePrefixView N :=
    AlexanderPrescribedPrefix.observationPrefixView (data := source)
      (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
      actual parsed sourceWellFormed ell positive tau
  let reduction : PrescribedTopologicalReduction view.data ε stopped.trajectory tau T :=
    AlexanderPrescribedPrefix.observationPrescribedReduction (data := source)
      (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
      stopped actual parsed sourceWellFormed ell positive tau exactLaw after duration band
  have labels : Definition43PositiveParticleLabelAgreement view reduction :=
    AlexanderPrescribedPrefix.observationPrescribedReduction_particleLabelAgreement
      (data := source) (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
      stopped actual parsed sourceWellFormed ell positive tau exactLaw after duration band
  refine ⟨view, ⟨Definition43HistoryReductionWitness.positiveLayers view stopped.trajectory
    stopped.admissible history reduction labels⟩, ?_⟩
  intro Lambda Gamma pair
  have histories : stopped.history T = certificate.history T := Subtype.ext history
  have comparison := AlexanderPrescribedPrefix.observation_clusterGate_iff_history
    (data := source) (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
    stopped actual parsed sourceWellFormed ell positive tau exactLaw after positiveTime terminalFree
    Lambda Gamma pair
  simpa only [histories] using comparison

/-- Every actual concrete truncated certificate constructs its genuine
positive incoming reduction AND the exact source particle-count gate at
the ORIGINAL terminal. The proved unconditional bound supplies finiteness;
no exceptional-set, source, parse, oracle or free-terminal premise remains. -/
theorem ModifiedDynamicsCertificate.truncatedHistory_exists_positiveHistoryGate
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (ell : ℕ) (positive : 1 ≤ ell) (tau T : ℝ≥0)
    (duration : 0 < tau) (band : InPrescribedLayerBand ell tau T) :
    ∃ view : Definition43PositiveCMoleculePrefixView N,
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers view)) ∧
      ∀ pair : DistinctParticlePair N,
        Definition43ClusterGate .particleLineCount Λ Γ (.positiveLayers view) pair ↔
          alexanderTruncatedHistoryGoverningProperty Λ Γ T (certificate.history T) pair = true := by
  obtain ⟨view, witness, comparison⟩ := certificate.finiteIncoming_exists_positiveHistoryGate
    ((certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1.inter_of_left (Iio T))
    ell positive tau duration band
  exact ⟨view, witness, comparison Λ Γ⟩

end Boltzmann.HardSphere
