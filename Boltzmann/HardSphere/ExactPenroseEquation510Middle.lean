module

public import Boltzmann.HardSphere.ExactPenroseEquation510

/-!
# The boundary-certified middle multiplier for equation (5.28)

Equation (5.10) factors the truncated indicator of a one-layer molecule into
three pieces: the product of its reconstructed cluster indicators, the
positive interaction indicators joining distinct reconstructed clusters,
and the certified overlap-order indicator `1_prec`.

The middle multiplier used in equation (5.28) is the product of the last two
pieces.  It is not the `AL'(F)` noninteraction multiplier introduced later in
equation (5.29).  This file names the current boundary-certified middle,
proves its event characterization, and separates the certified
equation-(5.10) multiplier into the cluster product followed by the middle
multiplier.  The full-reduction order schedule implies the paper's literal
`1_prec` predicate, but its converse or redundancy on the other-factor
support remains open and is not hidden by these algebraic theorems.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Exact support of the reconstructed clusters -/

/-- The reconstructed exact clusters cover precisely the ambient particle
support of the one-layer molecule.  Both inclusions are consequences of the
line equivalences and their label-preservation laws; no support equality is
added to the equation-(5.10) carrier boundary. -/
theorem definition57ExactEquation510ClusterParticleSets_cover_ambient
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Finset.univ.biUnion
        (fun cluster : Definition57ExactCluster M.molecule ↦
          (boundary.clusters.molecule cluster).particleSet) =
      boundary.ambient.particleSet := by
  classical
  ext label
  constructor
  · rw [Finset.mem_biUnion]
    rintro ⟨cluster, _, hlabel⟩
    let reconstructed := boundary.clusters.molecule cluster
    let reconstructedLine : reconstructed.data.incidence.Line :=
      reconstructed.lineLabelEquiv.symm ⟨label, hlabel⟩
    let moleculeLine : M.molecule.data.incidence.Line :=
      ((boundary.clusters.realizes cluster).lineEquiv
        reconstructedLine).1
    have hreconstructed :
        (reconstructed.particleLabel reconstructedLine).1 = label.1 := by
      change (reconstructed.lineLabelEquiv reconstructedLine).1.1 = label.1
      rw [show reconstructed.lineLabelEquiv reconstructedLine =
          (⟨label, hlabel⟩ :
            Definition51SubsetLabel reconstructed.particleSet) by
        exact reconstructed.lineLabelEquiv.apply_symm_apply _]
    have hambient :
        (boundary.ambient.lineLabelEquiv moleculeLine).1.1 = label.1 := by
      calc
        _ = M.molecule.labels moleculeLine :=
          boundary.ambient.label_eq moleculeLine
        _ = (reconstructed.particleLabel reconstructedLine).1 :=
          (boundary.clusters.realizes cluster).label_eq
            reconstructedLine |>.symm
        _ = label.1 := hreconstructed
    have heq :
        (boundary.ambient.lineLabelEquiv moleculeLine).1 = label :=
      Subtype.ext hambient
    rw [← heq]
    exact (boundary.ambient.lineLabelEquiv moleculeLine).2
  · intro hlabel
    let moleculeLine : M.molecule.data.incidence.Line :=
      boundary.ambient.lineLabelEquiv.symm ⟨label, hlabel⟩
    let cluster := definition57ExactClusterOfLine M.molecule moleculeLine
    let clusterLine : Definition57ExactClusterLine M cluster :=
      ⟨moleculeLine, rfl⟩
    let reconstructed := boundary.clusters.molecule cluster
    let reconstructedLine : reconstructed.data.incidence.Line :=
      (boundary.clusters.realizes cluster).lineEquiv.symm clusterLine
    have hmolecule :
        ((boundary.clusters.realizes cluster).lineEquiv
          reconstructedLine).1 = moleculeLine := by
      simp [reconstructedLine, clusterLine]
    have hambient :
        (boundary.ambient.lineLabelEquiv moleculeLine).1.1 = label.1 := by
      simp [moleculeLine]
    have hreconstructed :
        (reconstructed.particleLabel reconstructedLine).1 = label.1 := by
      calc
        _ = M.molecule.labels
              ((boundary.clusters.realizes cluster).lineEquiv
                reconstructedLine).1 :=
          (boundary.clusters.realizes cluster).label_eq reconstructedLine
        _ = M.molecule.labels moleculeLine := by rw [hmolecule]
        _ = (boundary.ambient.lineLabelEquiv moleculeLine).1.1 :=
          (boundary.ambient.label_eq moleculeLine).symm
        _ = label.1 := hambient
    have heq : reconstructed.particleLabel reconstructedLine = label :=
      Subtype.ext hreconstructed
    rw [Finset.mem_biUnion]
    refine ⟨cluster, Finset.mem_univ _, ?_⟩
    rw [← heq]
    exact reconstructed.particleLabel_mem reconstructedLine

/-- Every individual reconstructed cluster support is contained in the
ambient particle support. -/
theorem definition57ExactEquation510ClusterParticleSet_subset_ambient
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (cluster : Definition57ExactCluster M.molecule) :
    (boundary.clusters.molecule cluster).particleSet ⊆
      boundary.ambient.particleSet := by
  intro label hlabel
  rw [← definition57ExactEquation510ClusterParticleSets_cover_ambient
    M boundary, Finset.mem_biUnion]
  exact ⟨cluster, Finset.mem_univ _, hlabel⟩

/-! ## The two factors of equation (5.10) relevant to equation (5.28) -/

/-- The product of the Definition-5.3 indicators of every exact cluster.
This is the local-component part of equation (5.10). -/
noncomputable def definition57ExactEquation510ClusterMultiplier
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Definition51FullConfiguration d N → ℝ :=
  fun z0 ↦
    ∏ cluster : Definition57ExactCluster M.molecule,
      definition53TruncatedMoleculeIndicator truncated
        (boundary.clusters.molecule cluster) z0

/-- The boundary-certified middle multiplier for equation (5.28): the
positive interaction product joining distinct clusters, multiplied by the
certified refinement of `1_prec`.  The selected-forest interpretation
requires a downstream equivalence with the joined-pair carrier. -/
noncomputable def definition57ExactEquation510MiddleMultiplier
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Definition51FullConfiguration d N → ℝ :=
  fun z0 ↦
    (∏ pair : Definition57ExactJoinedClusterEdgePair M,
      definition57ExactJoinedPairInteractionIndicator
        truncated M boundary z0 pair) *
      definition57PropositionIndicator
        (Definition57ExactCertifiedOverlapOrderEvent
          truncated M boundary.ambient z0)

/-- The event indicated by the boundary-certified equation-(5.28) middle. -/
def Definition57ExactEquation510MiddleEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  (∀ pair : Definition57ExactJoinedClusterEdgePair M,
    Definition57ExactJoinedPairInteractionEvent
      truncated M boundary z0 pair) ∧
    Definition57ExactCertifiedOverlapOrderEvent
      truncated M boundary.ambient z0

/-- The certified middle equals one precisely when every distinct joined-pair
interaction occurs and the certified individual-O-atom order event holds. -/
@[simp]
theorem definition57ExactEquation510MiddleMultiplier_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactEquation510MiddleMultiplier
        truncated M boundary z0 = 1 ↔
      Definition57ExactEquation510MiddleEvent
        truncated M boundary z0 := by
  classical
  constructor
  · intro hone
    have hpairs : ∀ pair : Definition57ExactJoinedClusterEdgePair M,
        Definition57ExactJoinedPairInteractionEvent
          truncated M boundary z0 pair := by
      intro pair
      by_contra hpair
      have hzero :
          (∏ current : Definition57ExactJoinedClusterEdgePair M,
            definition57ExactJoinedPairInteractionIndicator
              truncated M boundary z0 current) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ pair)
        exact (definition57PropositionIndicator_eq_zero_iff _).2 hpair
      rw [definition57ExactEquation510MiddleMultiplier, hzero] at hone
      norm_num at hone
    have horder : Definition57ExactCertifiedOverlapOrderEvent
        truncated M boundary.ambient z0 := by
      by_contra hnot
      simp [definition57ExactEquation510MiddleMultiplier,
        definition57PropositionIndicator, hnot] at hone
    exact ⟨hpairs, horder⟩
  · rintro ⟨hpairs, horder⟩
    have hpairProduct :
        (∏ pair : Definition57ExactJoinedClusterEdgePair M,
          definition57ExactJoinedPairInteractionIndicator
            truncated M boundary z0 pair) = 1 := by
      apply Finset.prod_eq_one
      intro pair _
      exact (definition57ExactJoinedPairInteractionIndicator_eq_one_iff
        truncated M boundary z0 pair).2 (hpairs pair)
    rw [definition57ExactEquation510MiddleMultiplier, hpairProduct]
    simpa using (definition57PropositionIndicator_eq_one_iff _).2 horder

/-! ## Exact separation of the equation-(5.10) multiplier -/

/-- The complete certified equation-(5.10) indicator is the product of its local
cluster multiplier and the certified middle multiplier used in equation
(5.28).
This is only reassociation of the three boundary-certified factors and does
not prove the missing `1_prec` converse. -/
theorem definition57ExactTruncatedMoleculeIndicator_factorization
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactTruncatedMoleculeIndicator
        truncated M boundary z0 =
      definition57ExactEquation510ClusterMultiplier
          truncated M boundary z0 *
        definition57ExactEquation510MiddleMultiplier
          truncated M boundary z0 := by
  rw [definition57Equation510AtCertifiedBoundary]
  unfold definition57ExactEquation510ClusterMultiplier
    definition57ExactEquation510MiddleMultiplier
  ring

/-- Operator form of the same factorization.  The middle multiplication
acts first, followed by multiplication by the product of local cluster
indicators, matching right-to-left operator composition. -/
theorem definition57ExactTruncatedMoleculeMultiplicationOperator_factorization
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    definition57MultiplicationOperator
        (definition57ExactTruncatedMoleculeIndicator
          truncated M boundary) =
      (definition57MultiplicationOperator
          (definition57ExactEquation510ClusterMultiplier
            truncated M boundary)).comp
        (definition57MultiplicationOperator
          (definition57ExactEquation510MiddleMultiplier
            truncated M boundary)) := by
  apply LinearMap.ext
  intro f
  funext z0
  change definition57ExactTruncatedMoleculeIndicator
      truncated M boundary z0 * f z0 =
    definition57ExactEquation510ClusterMultiplier
        truncated M boundary z0 *
      (definition57ExactEquation510MiddleMultiplier
        truncated M boundary z0 * f z0)
  rw [definition57ExactTruncatedMoleculeIndicator_factorization]
  ring

end

end Boltzmann.HardSphere
