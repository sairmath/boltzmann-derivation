import Boltzmann.HardSphere.AlexanderObservationClusterBounds
import Boltzmann.HardSphere.AlexanderIncomingHistoryGate
import Boltzmann.HardSphere.AlexanderIncomingCutGate

/-!
# Constructed incoming reductions with the exact source cluster bounds

An actual concrete truncated certificate constructs ONE original positive
view supplying the existing full history witness, the existing source
particle-line/recollision bound, and every queried source gate. No ambient
source, parse, physical reduction, finite count, exceptional-set or bound
certificate is assumed. The original incoming terminal may be a collision.

The stopped word is transported first to the SAME strict incoming terminal
and then to the original trajectory by whole-history equality. Its bounds
therefore follow from the ORIGINAL truncated collision law, not from an
unproved claim that the stopped continuation obeys the original future rule.
The graph maps then transfer them to the SAME final source view.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
open scoped NNReal

namespace Boltzmann.HardSphere

open Set Boltzmann.Molecule

/-- Every actual truncated positive incoming history constructs the
UNCHANGED source cluster-bound consumer, a genuine full-history witness,
and all queried source gates on ONE view. Finiteness, the original word
invariant and every physical/source map are derived. Original dimensions,
diameter, duration, band and incoming endpoint conventions are retained. -/
theorem ModifiedDynamicsCertificate.truncatedHistory_exists_positiveHistoryBounds
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (ell : ℕ) (positive : 1 ≤ ell) (tau T : ℝ≥0)
    (duration : 0 < tau) (band : InPrescribedLayerBand ell tau T) :
    ∃ view : Definition43PositiveCMoleculePrefixView N,
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers view)) ∧
      Definition43PositiveViewParticleLineClusterBounds Λ Γ view ∧
      ∀ (Lambda Gamma : ℕ) (pair : DistinctParticlePair N),
        Definition43ClusterGate .particleLineCount Lambda Gamma (.positiveLayers view) pair ↔
          alexanderTruncatedHistoryGoverningProperty Lambda Gamma T (certificate.history T) pair = true := by
  have finite := (certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1.inter_of_left (Iio T)
  have positiveIndex : 0 < (ell : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one positive)
  have positiveTime : 0 < T := (mul_pos positiveIndex duration).trans_le band.1
  obtain ⟨stopped, history, carrier⟩ := certificate.exists_incomingFreeContinuation positiveTime finite
  have allFinite : (collisionTimes ε stopped.trajectory).Finite := by rwa [carrier]
  obtain ⟨word, actual, _length⟩ := exists_actualBackwardCollisionWord_of_finite (T + 1)
    (allFinite.inter_of_left (Iio (T + 1)))
  have eventBefore (t : ℝ≥0) (event : Boltzmann.HardSphere.CollisionAt ε stopped.trajectory t) : t < T := by
    have member : t ∈ collisionTimes ε stopped.trajectory := event
    rw [carrier] at member
    exact member.2
  have after : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  have incomingActual : ActualBackwardCollisionWord ε stopped.trajectory T word :=
    actual.of_incomingEvent_iff (fun t event =>
      ⟨fun _ => eventBefore t event, fun before => before.trans after⟩)
  have originalActual : ActualBackwardCollisionWord ε certificate.trajectory T word :=
    incomingActual.of_prefixEquivalent history
  have bounded := (certificate.truncatedWord_cluster_bounds hΛ originalActual).1
  let source : MoleculeData := AlexanderWordIncidence.observationMolecule actual ell positive tau
  have sourceWellFormed : source.WellFormed :=
    AlexanderWordIncidence.observationMoleculeWellFormed actual ell positive tau
  have parsed : AlexanderPrescribedWordParse source (AlexanderWordIncidence.lineLabels word)
      word Finset.univ := AlexanderWordIncidence.selfParse word actual ell positive tau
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
    stopped.admissible history reduction labels⟩, ?_, ?_⟩
  · exact AlexanderPrescribedPrefix.observation_clusterBounds_of_wordInvariant
      (data := source) (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
      stopped actual parsed sourceWellFormed ell positive tau exactLaw after positiveTime bounded
  · intro Lambda Gamma pair
    have histories : stopped.history T = certificate.history T := Subtype.ext history
    have comparison := AlexanderPrescribedPrefix.observation_clusterGate_iff_history
      (data := source) (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
      stopped actual parsed sourceWellFormed ell positive tau exactLaw after positiveTime terminalFree
      Lambda Gamma pair
    simpa only [histories] using comparison

end Boltzmann.HardSphere
