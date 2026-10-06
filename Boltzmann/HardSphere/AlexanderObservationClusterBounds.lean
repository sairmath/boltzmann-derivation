module

public import Boltzmann.HardSphere.AlexanderSourceClusterInvariant
public import Boltzmann.HardSphere.AlexanderObservationGate

/-!
# Actual word bounds on the original observation view

The physical closed-event graph and the exact word graph are genuinely
isomorphic to the SAME source incidence graph. Their carrier maps transport
the word invariant to the existing positive-view particle/recollision bound.
The final view retains its original duration, positive layers and terminal;
an internal grid reduction is used only to reuse the physical graph API.

The word bound is explicit in this generic transport lemma. The next module
derives it from the original truncated certificate at the original STRICT
incoming terminal, without imposing it as a final theorem premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

/-- Transport a bound on the actual event word to EVERY component of the
ORIGINAL positive observation view, using the two genuine graph maps.
Neither component counts nor recollision comparisons identify the maps. -/
theorem observation_clusterBounds_of_wordInvariant
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε Pro Z)
    {S T : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory S word)
    (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)
    (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0)
    (exactLaw : ∀ t, CollisionAt ε certificate.trajectory t → (t < S ↔ t ≤ T))
    (after : T < S) (positiveTime : 0 < T) {Lambda Gamma : ℕ}
    (bounded : AlexanderTruncatedGraphInvariant (alexanderCollisionWordGraph word) Lambda Gamma) :
    Definition43PositiveViewParticleLineClusterBounds Lambda Gamma
      (observationPrefixView actual parsed source ell positive tau) := by
  let auxiliary := observationMolecule actual parsed source 1 (Nat.le_refl 1) T
  have horizon : reductionHorizon auxiliary T = T := by
    simp only [auxiliary, reductionHorizon, observationMolecule, observationLayers,
      alexanderObservationBounds, Nat.cast_one, one_mul]
  have gridLaw : ∀ t, CollisionAt ε certificate.trajectory t →
      (t < S ↔ t ≤ reductionHorizon auxiliary T) := by
    simpa only [horizon] using exactLaw
  have gridAfter : reductionHorizon auxiliary T < S := by rwa [horizon]
  have gridBand : InPrescribedLayerBand 1 T (reductionHorizon auxiliary T) := by
    rw [horizon]
    exact InPrescribedLayerBand.of_first positiveTime le_rfl
  let prescribed : PrescribedTopologicalReduction auxiliary ε certificate.trajectory T
      (reductionHorizon auxiliary T) :=
    observationPrescribedReduction certificate actual parsed source 1 (Nat.le_refl 1) T
      gridLaw gridAfter positiveTime gridBand
  let reduction : TopologicalReduction auxiliary ε certificate.trajectory T := prescribed.alexander_at_gridHorizon
  letI := reduction.closedIncomingCollisionTimeFintype gridLaw
  apply ((observationPrefixView actual parsed source ell positive tau).alexander_clusterBounds_iff_cGraphInvariant
    Lambda Gamma).mpr
  exact (alexanderTruncatedGraphInvariant_iff_of_iso
    (reduction.closedIncomingCollisionGraphIso certificate.admissible gridLaw) Lambda Gamma).mpr
      ((alexanderTruncatedGraphInvariant_iff_of_iso actual.incomingCollisionGraphIso Lambda Gamma).mp bounded)

end Boltzmann.Molecule.AlexanderPrescribedPrefix
