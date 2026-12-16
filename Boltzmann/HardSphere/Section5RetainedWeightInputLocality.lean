module

public import Boltzmann.HardSphere.Section5PaperWeightInputLocality
public import Boltzmann.HardSphere.Section5RetainedActualPenroseOperator
public import Boltzmann.HardSphere.Section5RetainedComplementCreation

/-!
# A local representative of the complete retained Penrose weight

Retain the original sign, full chronological paper event and every allowed
prime factor. The already proved intrinsic retained C-base formula places
all noninteraction inputs on the same retained physical labels.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

theorem owned_interaction_local
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    {first second : Definition51FullConfiguration d N}
    (same : ∀ label : Definition46ParticleLabel N, label.1 ∈ M.molecule.labels.labelSet →
      first label = second label)
    (left right : Definition57ExactClusterEdge M) :
    edgeBundleInteraction hd positive Lambda Gamma tau first
        (canonicalOwnedEdgeBundle M boundary left) (canonicalOwnedEdgeBundle M boundary right) ↔
      edgeBundleInteraction hd positive Lambda Gamma tau second
        (canonicalOwnedEdgeBundle M boundary left) (canonicalOwnedEdgeBundle M boundary right) := by
  have clusterSame (cluster : Definition57ExactCluster M.molecule)
      (label : Definition46ParticleLabel N)
      (member : label ∈ (boundary.clusters.molecule cluster).particleSet) :
      first label = second label := by
    obtain ⟨line, lineEq⟩ := (boundary.clusters.molecule cluster).lineLabelEquiv.surjective ⟨label, member⟩
    apply same label
    apply (M.molecule.labels.mem_labelSet _).mpr
    exact ⟨((boundary.clusters.realizes cluster).lineEquiv line).1,
      ((boundary.clusters.realizes cluster).label_eq line).symm.trans
        (congrArg (fun value => value.1.1) lineEq)⟩
  unfold edgeBundleInteraction
  apply exists_congr
  intro disjoint
  exact existsEdgeInteraction_input_congr hd positive Lambda Gamma tau
    ⟨(boundary.clusters.molecule left.1), (boundary.clusters.molecule right.1), disjoint⟩
    (clusterSame left.1) (clusterSame right.1) _ _

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)

/-- Full original retained weight with its AE paper factor written as the
BODY times existence of the original ordered O contacts. -/
def retainedLocalSignedWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  overlapAtomSign (retainedCanonicalOneLayer split).molecule.data *
    (clusterSupportIndicator (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial *
      definition57PropositionIndicator
        (paperOrderedContactEvent (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
          hd positive parameters.Lambda parameters.Gamma tau.1 (retainedCanonicalIndex split) initial)) *
    retainedPhysicalAllowedMultiplier split hd positive tau.1 initial small

/-- This is the same complete original signed weight almost everywhere. -/
theorem ae_retainedCanonicalSignedWeight_eq_local :
    retainedCanonicalSignedWeight hd positive tau split =ᵐ[volume]
      retainedLocalSignedWeight hd positive tau split small := by
  filter_upwards [ae_paperWeight_eq_body_mul_orderedContact
    (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split) hd positive
    parameters.Lambda parameters.Gamma tau.1 (retainedCanonicalIndex split)] with initial paper
  rw [← retainedActualPenroseWeight_eq_canonical hd positive tau split small initial]
  unfold retainedActualPenroseWeight retainedLocalSignedWeight
  rw [paper]

/-- All original AL-prime factors depend only on retained particle inputs. -/
theorem retainedPhysicalAllowedMultiplier_input_congr
    {first second : Definition51FullConfiguration d N}
    (same : ∀ label : Definition46ParticleLabel N,
      label.1 ∈ (retainedCanonicalOneLayer split).molecule.labels.labelSet →
        first label = second label) :
    retainedPhysicalAllowedMultiplier split hd positive tau.1 first small =
      retainedPhysicalAllowedMultiplier split hd positive tau.1 second small := by
  have baseSame : ∀ label : Definition46ParticleLabel N,
      label.1 ∈ (retainedCBaseOneLayer split).molecule.labels.labelSet →
        first label = second label := by
    intro label member
    apply same label
    rw [retainedCanonical_labelSet_eq_base]
    exact member
  unfold retainedPhysicalAllowedMultiplier
  apply Finset.prod_congr rfl
  intro overlap _
  unfold retainedPhysicalNoninteractionFactor restrictedCBaseNoninteractionFactor
  rw [propext (owned_interaction_local (retainedCBaseOneLayer split) (retainedCBaseBoundary split)
    hd positive parameters.Lambda parameters.Gamma tau.1 baseSame _ _)]

/-- The complete local signed weight is constant under every change of
outside coordinates, with no factor or order condition omitted. -/
theorem retainedLocalSignedWeight_input_congr
    {first second : Definition51FullConfiguration d N}
    (same : ∀ label : Definition46ParticleLabel N,
      label.1 ∈ (retainedCanonicalOneLayer split).molecule.labels.labelSet →
        first label = second label) :
    retainedLocalSignedWeight hd positive tau split small first =
      retainedLocalSignedWeight hd positive tau split small second := by
  unfold retainedLocalSignedWeight
  rw [body_orderedContact_input_congr (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
    hd positive parameters.Lambda parameters.Gamma tau.1 same (retainedCanonicalIndex split),
    retainedPhysicalAllowedMultiplier_input_congr hd positive tau split small same]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
