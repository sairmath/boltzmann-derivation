module

public import Boltzmann.HardSphere.Section14ActualAllOBody
public import Boltzmann.HardSphere.Section14ActualAllOOperator

/-!
# The remaining actual all-O physical factors

The proved BODY law is transferred through the genuine physical product
chart. Fubini supplies a good complementary section, and actual input
locality compares that section with the native definition at zero.
No ambient AE law is evaluated at a frozen complementary tuple.

The original signed O-contact and AL-prime factors remain literal.
They are read inside the actual signed native operator at its inverse
physical input; identifying those events with the retained contact
kernel is the remaining all-O marginal step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAllOWeight

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological Section14ActualAllOBody Section14ActualAllOOperator
open scoped NNReal

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) H)
private abbrev localM (part : Part split small H) :=
  definition514ActualComponentOneLayerMolecule (retained split small) H part
private abbrev boundary (part : Part split small H) :=
  definition57ExactCanonicalCarrierBoundary_of_labels (localM split small H part)
    (markedActualDeletion split small H roots part) (markedActualComponentBounds split small H roots part)
    (localM split small H part).molecule.labels.injective
private abbrev index (part : Part split small H) :=
  definition57ExactPaperOAtomIndexing_of_forest (localM split small H part)
    ((definition514ActualComponentRestriction (retained split small) H part).deletedClusterGraph_isForest_of_source
      (retained split small).2.1.2.2.2.2.2)
private abbrev chart (part : Part split small H) (d : ℕ) :=
  canonicalProductCoordinates (localM split small H part)
    (markedActualComponentBounds split small H roots part) d

private theorem ae_nativeBody
    (part : Part split small H)
    (noC : ∀ atom : (localM split small H part).molecule.data.incidence.Atom,
      (localM split small H part).molecule.data.incidence.atomKind atom ≠ .C)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    (fun initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount =>
      clusterSupportIndicator (localM split small H part) (boundary split small H roots part)
        hd positive parameters.Lambda parameters.Gamma tau.1
        ((chart split small H roots part d).symm (initial, 0))) =ᵐ[volume] fun _ => 1 := by
  let M := localM split small H part
  let bounds := markedActualComponentBounds split small H roots part
  letI : Fintype (Definition51ComplementLabel
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :=
    canonicalComplementLabelFintype _
  let coordinates := canonicalProductCoordinates M bounds d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  have pulled := ((canonicalProductCoordinates_measurePreserving M bounds d).symm coordinates).quasiMeasurePreserving.ae
    (ae_actualAllO_clusterSupportIndicator M (boundary split small H roots part) noC
      hd positive parameters.Lambda parameters.Gamma tau)
  have sectionLaw : ∀ᵐ initial : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ᵐ frozen : Complement ∂volume,
        clusterSupportIndicator M (boundary split small H roots part)
          hd positive parameters.Lambda parameters.Gamma tau.1
          (coordinates.symm (initial, frozen)) = 1 := Measure.ae_ae_of_ae_prod pulled
  filter_upwards [sectionLaw] with initial sections
  change ∀ᵐ frozen : Complement ∂volume,
    clusterSupportIndicator M (boundary split small H roots part)
      hd positive parameters.Lambda parameters.Gamma tau.1
      (coordinates.symm (initial, frozen)) = 1 at sections
  obtain ⟨frozen, good⟩ := sections.exists
  have same : clusterSupportIndicator M (boundary split small H roots part)
      hd positive parameters.Lambda parameters.Gamma tau.1 (coordinates.symm (initial, frozen)) =
      clusterSupportIndicator M (boundary split small H roots part)
        hd positive parameters.Lambda parameters.Gamma tau.1 (coordinates.symm (initial, 0)) := by
    apply clusterSupportIndicator_input_congr M (boundary split small H roots part)
      hd positive parameters.Lambda parameters.Gamma tau.1
    intro label member
    obtain ⟨line, lineEq⟩ := (M.molecule.labels.mem_labelSet label.1).mp member
    have physical : (⟨M.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label :=
      Subtype.ext lineEq
    have inputRead (rest : Complement) :
        canonicalPhysicalInput M bounds (coordinates.symm (initial, rest)) = initial :=
      (canonicalProductCoordinates_fst M bounds (coordinates.symm (initial, rest))).symm.trans
        (congrArg Prod.fst (coordinates.apply_symm_apply (initial, rest)))
    rw [← physical,
      ← canonicalPhysicalInput_line M bounds (coordinates.symm (initial, frozen)) line,
      ← canonicalPhysicalInput_line M bounds (coordinates.symm (initial, 0)) line,
      inputRead frozen, inputRead 0]
  exact same.symm.trans good

/-- The literal remaining original signed ordered-O and AL-prime
multiplier, in the actual native physical input coordinates. -/
def actualAllOOrderedAllowedWeight
    (part : Part split small H)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount) : ℝ :=
  let ambient := (chart split small H roots part d).symm (initial, 0)
  overlapAtomSign (localM split small H part).molecule.data *
    definition57PropositionIndicator
      (paperOrderedContactEvent (localM split small H part) (boundary split small H roots part)
        hd positive parameters.Lambda parameters.Gamma tau.1 (index split small H part) ambient) *
    markedActualAllowedMultiplier (canonicalSourceSplit split) small H hd positive tau.1 ambient part

/-- The actual native BODY source removes exactly that factor; both
original O-contact and AL-prime factors remain unchanged. -/
theorem ae_actualAllO_nativeWeight
    (part : Part split small H)
    (noC : ∀ atom : (localM split small H part).molecule.data.incidence.Atom,
      (localM split small H part).molecule.data.incidence.atomKind atom ≠ .C)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    markedActualNativeLocalWeight split small H roots hd positive tau part =ᵐ[volume]
      actualAllOOrderedAllowedWeight split small H roots part hd positive tau := by
  filter_upwards [ae_nativeBody split small H roots part noC hd positive tau] with initial body
  unfold markedActualNativeLocalWeight markedActualComponentLocalWeight
    actualAllOOrderedAllowedWeight
  rw [body, one_mul]

/-- The signed native operator now consumes the genuine all-O BODY
producer at its inverse input. No original event factor is discarded. -/
theorem ae_actualAllO_nativeOperator_orderedAllowed
    (part : Part split small H)
    (noC : ∀ atom : (localM split small H part).molecule.data.incidence.Atom,
      (localM split small H part).molecule.data.incidence.atomKind atom ≠ .C)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (localM split small H part).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (localM split small H part).molecule.data.incidence.lineCount → ℝ,
        markedActualNativeLocalOperator split small H roots hd positive tau part density output =
          actualAllOOrderedAllowedWeight split small H roots part hd positive tau
            (configurationFreeTransport (-(tau.1 : ℝ)) output) *
          density (configurationFreeTransport (-(tau.1 : ℝ)) output) := by
  have raw := ae_actualAllO_nativeOperator split small H roots part noC hd positive tau
  have weights := (measurePreserving_configurationFreeTransport (-(tau.1 : ℝ))).quasiMeasurePreserving.ae
    (ae_actualAllO_nativeWeight split small H roots part noC hd positive tau)
  filter_upwards [raw, weights] with output same weight
  intro density
  rw [same, weight]

end
end Boltzmann.HardSphere.Section14ActualAllOWeight
