module

public import Boltzmann.HardSphere.AlexanderPrescribedObservationView
public import Boltzmann.HardSphere.AlexanderPrescribedFixedLayerReduction
public import Boltzmann.HardSphere.AlexanderPhysicalReductionGate

/-!
# Physical history gates on the original prescribed observation view

The observation view retains its ORIGINAL layers and duration. To reuse
the established physical graph isomorphism, an auxiliary one-layer grid
reduction is constructed at the SAME physical terminal. It has exactly
the same incidence, events, maximal pieces and original particle labels.
Actual member-edge realization identifies its physical line map; counts
are consequences of the genuine graph transport, not supplied premises.

The terminal is explicitly collision-free for this generic comparison.
The incoming stopped continuation derives that condition in the next
module without assuming that the original terminal is collision-free.
Only the particle-line-count gate is compared, not the printed atom-count
alternative or a construction of the global semantic oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
  {Z : Boltzmann.Configuration d data.incidence.lineCount}
  (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {S T : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε certificate.trajectory S word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)
  (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0)
  (exactLaw : ∀ t, CollisionAt ε certificate.trajectory t → (t < S ↔ t ≤ T))
  (after : T < S) (positiveTime : 0 < T)
  (terminalFree : ¬ CollisionAt ε certificate.trajectory T)

include exactLaw after positiveTime terminalFree

/-- The source particle-count predicate on the ORIGINAL observation view
equals the physical gate at the SAME incoming terminal. No source count,
line/particle identification, oracle soundness or layer uniqueness is assumed.
The auxiliary grid changes none of the final view's data. -/
theorem observation_orderedGate_iff_history
    (Lambda Gamma : ℕ) (first second : Fin data.incidence.lineCount) (different : first ≠ second) :
    Definition43OrderedClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (observationPrefixView actual parsed source ell positive tau)) first second ↔
      alexanderTruncatedHistoryGoverningProperty Lambda Gamma T (certificate.history T)
        (distinctParticlePair first second different) = true := by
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
  have physicalLabels : (labels : (incidence data completed).Line → Fin data.incidence.lineCount) =
      reduction.lineParticle := by
    apply reduction.lineParticle_unique
    intro edge
    change labels ((incidence data completed).lineOfEdge edge) =
      (closedSegmentPieceEquiv certificate actual parsed source gridAfter gridLaw
        ((incidence data completed).maximalOvSegmentOf edge)).1.particle
    exact (closedSegmentPieceEquiv_realizes_of_mem certificate actual parsed source gridAfter gridLaw
      _ ((incidence data completed).mem_maximalOvSegmentOf edge)).1.symm
  have isC : auxiliary.IsCMolecule := observationMolecule_isCMolecule actual parsed source 1 (Nat.le_refl 1) T
  have labelEquiv : (reduction.alexanderPositivePrefixView isC certificate.admissible).particleLabelEquiv =
      labels := by
    apply Equiv.ext
    intro line
    exact (congrFun physicalLabels line).symm
  have peer := (reduction.alexanderPositivePrefixView isC certificate.admissible).alexander_orderedGate_iff_cGraph
    Lambda Gamma first second
  rw [labelEquiv] at peer
  refine ((observationPrefixView actual parsed source ell positive tau).alexander_orderedGate_iff_cGraph
    Lambda Gamma first second).trans (peer.symm.trans ?_)
  apply reduction.alexander_orderedGate_iff_history isC certificate.admissible _ Lambda Gamma first second different
  intro t collision
  rw [horizon]
  exact ⟨le_of_lt, fun within => lt_of_le_of_ne within (fun equal => terminalFree (equal ▸ collision))⟩

/-- The same comparison descends to the EXISTING unordered physical pair
carrier, so exchanging an ordered presentation changes neither predicate. -/
theorem observation_clusterGate_iff_history
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair data.incidence.lineCount) :
    Definition43ClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (observationPrefixView actual parsed source ell positive tau)) pair ↔
      alexanderTruncatedHistoryGoverningProperty Lambda Gamma T (certificate.history T) pair = true := by
  rcases pair with ⟨rawPair, distinct⟩
  induction rawPair using Sym2.inductionOn with
  | _ first second =>
      have different : first ≠ second := by simpa only [Sym2.mk_isDiag_iff] using distinct
      exact observation_orderedGate_iff_history certificate actual parsed source ell positive tau
        exactLaw after positiveTime terminalFree Lambda Gamma first second different

end Boltzmann.Molecule.AlexanderPrescribedPrefix
