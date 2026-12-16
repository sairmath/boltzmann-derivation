module

public import Boltzmann.HardSphere.Section5CanonicalAmbientPaperWeight
public import Boltzmann.HardSphere.Section5CanonicalAmbientAllowedFactors
public import Boltzmann.HardSphere.Section5RetainedPenroseMarginal

/-!
# The same complete retained Penrose weight in every containing sector

Use the original retained molecule, original complete deletion and original
intrinsic AL-prime set. Changing the containing sector changes only label
bounds. The native signed multiplier agrees almost everywhere, as required
when identifying the retained operator in (5.38)--(5.39).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section
local instance retainedAmbientComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d K N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)

local notation "M" => retainedCanonicalOneLayer split
local notation "B" => retainedCBaseOneLayer split

private theorem base_bounds (bounds : ∀ line, (M).molecule.labels line ∈ Finset.Icc 1 K)
    (line : (B).molecule.data.incidence.Line) : (B).molecule.labels line ∈ Finset.Icc 1 K := by
  have member : (B).molecule.labels line ∈ (M).molecule.labels.labelSet := by
    rw [retainedCanonical_labelSet_eq_base]
    exact ((B).molecule.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  obtain ⟨original, equal⟩ := ((M).molecule.labels.mem_labelSet _).mp member
  exact equal ▸ bounds original

variable (bounds : ∀ line, (retainedCanonicalOneLayer split).molecule.labels line ∈ Finset.Icc 1 K)
private def ambientBoundary : Definition57ExactEquation510CarrierBoundary K ell M :=
  definition57ExactCanonicalCarrierBoundary_of_labels (N := K) (ell := ell) M (retainedCanonicalDeletion split) bounds
    (M).molecule.labels.injective
private def ambientBaseBoundary : Definition57ExactEquation510CarrierBoundary K ell B :=
  definition57ExactCanonicalCarrierBoundary_of_labels (N := K) (ell := ell) B (retainedCBaseDeletion split)
    (base_bounds (K := K) split bounds) (B).molecule.labels.injective
local notation "boundary" => ambientBoundary split bounds
local notation "baseBoundary" => ambientBaseBoundary split bounds

private def ambientLocalWeight (initial : Definition51FullConfiguration d K) : ℝ :=
  overlapAtomSign (M).molecule.data *
    (clusterSupportIndicator M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial *
      definition57PropositionIndicator
        (paperOrderedContactEvent M boundary hd positive parameters.Lambda parameters.Gamma tau.1
          (retainedCanonicalIndex split) initial)) *
    ∏ overlap ∈ retainedPhysicalAllowedPrime split small,
      (1 - definition57PropositionIndicator
        (edgeBundleInteraction hd positive parameters.Lambda parameters.Gamma tau.1 initial
          (canonicalOwnedEdgeBundle B baseBoundary
            (definition57ExactClusterEdgeOfRawEdge B overlap.1.1.1))
          (canonicalOwnedEdgeBundle B baseBoundary
            (definition57ExactClusterEdgeOfRawEdge B overlap.1.1.2))))

/-- The original full signed retained multiplier evaluated in any sector
containing its physical labels; its AL-prime set is the original full set. -/
def retainedNativeAmbientPenroseWeight
    (initial : Configuration d (M).molecule.data.incidence.lineCount) : ℝ :=
  ambientLocalWeight hd positive tau split small bounds
    ((canonicalProductCoordinates M bounds d).symm (initial, 0))

private theorem ae_full_weight_allInputs :
    ∀ᵐ firstInput : Definition51FullConfiguration d N ∂volume,
      ∀ secondInput : Definition51FullConfiguration d K,
      (∀ line : (M).molecule.data.incidence.Line, secondInput ⟨(M).molecule.labels line, bounds line⟩ =
        firstInput ⟨(M).molecule.labels line, retainedCanonical_labelBounds split line⟩) →
      retainedLocalSignedWeight hd positive tau split small firstInput =
        ambientLocalWeight hd positive tau split small bounds secondInput := by
  filter_upwards [ae_canonicalAmbient_paperEvent_allInputs M (retainedCanonicalDeletion split)
    (retainedCanonical_labelBounds split) bounds hd positive parameters.Lambda parameters.Gamma tau
      (retainedCanonicalIndex split),
    ae_canonicalAmbient_ownedInteraction_allInputs B (retainedCBaseDeletion split)
      (base_bounds split (retainedCanonical_labelBounds split)) (base_bounds split bounds)
      hd positive parameters.Lambda parameters.Gamma] with firstInput paper owned
  intro secondInput phases
  have basePhases : ∀ line, secondInput ⟨(B).molecule.labels line, base_bounds split bounds line⟩ =
      firstInput ⟨(B).molecule.labels line, base_bounds split (retainedCanonical_labelBounds split) line⟩ := by
    intro line
    have member : (B).molecule.labels line ∈ (M).molecule.labels.labelSet := by
      rw [retainedCanonical_labelSet_eq_base]
      exact ((B).molecule.labels.mem_labelSet _).mpr ⟨line, rfl⟩
    obtain ⟨original, equal⟩ := ((M).molecule.labels.mem_labelSet _).mp member
    have left : (⟨(M).molecule.labels original, bounds original⟩ : Definition46ParticleLabel K) =
        ⟨(B).molecule.labels line, base_bounds split bounds line⟩ := Subtype.ext equal
    have right : (⟨(M).molecule.labels original, retainedCanonical_labelBounds split original⟩ : Definition46ParticleLabel N) =
        ⟨(B).molecule.labels line, base_bounds split (retainedCanonical_labelBounds split) line⟩ := Subtype.ext equal
    rw [← left, ← right]
    exact phases original
  unfold retainedLocalSignedWeight ambientLocalWeight
  rw [paper secondInput phases]
  apply congrArg (fun multiplier => overlapAtomSign (M).molecule.data *
    (clusterSupportIndicator M boundary hd positive parameters.Lambda parameters.Gamma tau.1 secondInput *
      definition57PropositionIndicator (paperOrderedContactEvent M boundary hd positive parameters.Lambda
        parameters.Gamma tau.1 (retainedCanonicalIndex split) secondInput)) * multiplier)
  unfold retainedPhysicalAllowedMultiplier
  apply Finset.prod_congr rfl
  intro overlap _
  unfold retainedPhysicalNoninteractionFactor restrictedCBaseNoninteractionFactor
  exact congrArg (fun event : Prop => (1 : ℝ) - definition57PropositionIndicator event)
    (propext (owned secondInput basePhases
    (definition57ExactClusterEdgeOfRawEdge B overlap.1.1.1)
    (definition57ExactClusterEdgeOfRawEdge B overlap.1.1.2) tau.1))

/-- The original complete retained native weight is independent of the
containing sector, with sign, all ordered contacts and all AL-prime factors. -/
theorem ae_retainedNativePenroseWeight_ambient_eq :
    retainedNativePenroseWeight hd positive tau split small =ᵐ[volume]
      retainedNativeAmbientPenroseWeight hd positive tau split small bounds := by
  let firstChart := canonicalProductCoordinates M (retainedCanonical_labelBounds split) d
  let secondChart := canonicalProductCoordinates M bounds d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N (M).molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  haveI : SigmaFinite (volume : Measure (Configuration d (M).molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  have comparisons := ((canonicalProductCoordinates_measurePreserving M
    (retainedCanonical_labelBounds split) d).symm firstChart).quasiMeasurePreserving.ae
      (ae_full_weight_allInputs hd positive tau split small bounds)
  filter_upwards [Measure.ae_ae_of_ae_prod comparisons] with native good
  obtain ⟨frozen, compare⟩ := good.exists
  let source := firstChart.symm (native, frozen)
  let target := secondChart.symm (native, 0)
  have sourceRead : canonicalPhysicalInput M (retainedCanonical_labelBounds split) source = native :=
    (canonicalProductCoordinates_fst M (retainedCanonical_labelBounds split) source).symm.trans
      (congrArg Prod.fst (firstChart.apply_symm_apply (native, frozen)))
  have targetRead : canonicalPhysicalInput M bounds target = native :=
    (canonicalProductCoordinates_fst M bounds target).symm.trans
      (congrArg Prod.fst (secondChart.apply_symm_apply (native, 0)))
  have phases : ∀ line, target ⟨(M).molecule.labels line, bounds line⟩ =
      source ⟨(M).molecule.labels line, retainedCanonical_labelBounds split line⟩ := by
    intro line
    rw [← canonicalPhysicalInput_line M bounds target line,
      ← canonicalPhysicalInput_line M (retainedCanonical_labelBounds split) source line, targetRead, sourceRead]
  exact (retainedLocalSignedWeight_product hd positive tau split small native frozen).symm.trans
    (compare target phases)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
