module

public import Boltzmann.HardSphere.Section14ActualAtomFreeBody
public import Boltzmann.HardSphere.Section5MarkedActualNativeLocal

/-!
# The complete actual weight in the atom-free native row

The actual BODY producer, empty ordered contacts and impossible ordered
line pairs prove the original signed ambient weight equals one AE.
Complementary Fubini and the existing actual input locality then produce
the native weight law. No ambient AE law is restricted to a zero slice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAtomFreeWeight

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological Section14ActualAtomFreeBody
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

variable (part : Part split small H)
  [IsEmpty (localM split small H part).molecule.data.incidence.Atom]
  [Subsingleton (localM split small H part).molecule.data.incidence.Line]

omit [IsEmpty (localM split small H part).molecule.data.incidence.Atom] in
include roots in
/-- Actual AL-prime contains no ordered pair on this single-line slot. -/
theorem actualAtomFree_allowedMultiplier {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N) :
    markedActualAllowedMultiplier (canonicalSourceSplit split) small H hd positive tau initial part = 1 := by
  let base := markedActualCBase (canonicalSourceSplit split) small H part
  let lines := (markedActualDeletion split small H roots part).deletion.lineEquiv.trans
    (markedActualTerminalPhysicalIso split small H roots part).dataIso.incidenceIso.lineEquiv
  letI : Subsingleton base.data.incidence.Line :=
    ⟨fun first second => lines.symm.injective (Subsingleton.elim _ _)⟩
  letI : IsEmpty (Definition510LabeledPossibleOverlap base) := ⟨fun overlap => by
    have same : base.data.incidence.lineOfEdge overlap.1.1.1 =
        base.data.incidence.lineOfEdge overlap.1.1.2 := Subsingleton.elim _ _
    have ordered := overlap.1.2
    rw [same] at ordered
    exact lt_irrefl _ ordered⟩
  have empty : markedActualAllowedPrime (canonicalSourceSplit split) small H part = ∅ :=
    Finset.eq_empty_of_isEmpty _
  simp only [markedActualAllowedMultiplier, empty, Finset.prod_empty]

/-- The complete original signed slot weight is one on the actual
ambient initial conull set. All three original factors are retained. -/
theorem ae_actualAtomFree_componentWeight {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    markedActualComponentLocalWeight split small H roots hd positive tau part =ᵐ[volume]
      fun _ => 1 := by
  have sign : overlapAtomSign (localM split small H part).molecule.data = 1 := by
    have cOnly : (localM split small H part).molecule.data.IsCMolecule :=
      fun atom => isEmptyElim atom
    rw [overlapAtomSign, cOnly.overlapAtomNumber_eq_zero, pow_zero]
  filter_upwards [ae_bodyOrderedWeight_atomFree (localM split small H part)
    (boundary split small H roots part) (index split small H part)
    hd positive parameters.Lambda parameters.Gamma tau] with initial body
  unfold markedActualComponentLocalWeight
  rw [sign, body, actualAtomFree_allowedMultiplier split small H roots part hd positive tau.1 initial]
  norm_num

/-- Native initial AE weight readback comes from a genuine good
complementary section and actual locality, rather than evaluation at zero. -/
theorem ae_actualAtomFree_nativeWeight {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    markedActualNativeLocalWeight split small H roots hd positive tau part =ᵐ[volume]
      fun _ => 1 := by
  let M := localM split small H part
  let bounds := markedActualComponentBounds split small H roots part
  letI : Fintype (Definition51ComplementLabel
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :=
    canonicalComplementLabelFintype _
  let chart := canonicalProductCoordinates M bounds d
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
  have pulled := ((canonicalProductCoordinates_measurePreserving M bounds d).symm chart).quasiMeasurePreserving.ae
    (ae_actualAtomFree_componentWeight split small H roots part hd positive tau)
  have sectionLaw : ∀ᵐ initial : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ᵐ frozen : Complement ∂volume,
        markedActualComponentLocalWeight split small H roots hd positive tau part
          (chart.symm (initial, frozen)) = 1 := Measure.ae_ae_of_ae_prod pulled
  filter_upwards [sectionLaw] with initial sections
  change ∀ᵐ frozen : Complement ∂volume,
    markedActualComponentLocalWeight split small H roots hd positive tau part
      (chart.symm (initial, frozen)) = 1 at sections
  obtain ⟨frozen, good⟩ := sections.exists
  have same : markedActualComponentLocalWeight split small H roots hd positive tau part
      (chart.symm (initial, frozen)) =
        markedActualNativeLocalWeight split small H roots hd positive tau part initial := by
    apply markedActualComponentLocalWeight_input_congr split small H roots hd positive tau part
    intro label member
    obtain ⟨line, lineEq⟩ := (M.molecule.labels.mem_labelSet label.1).mp member
    have physical : (⟨M.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label :=
      Subtype.ext lineEq
    have inputRead (rest : Complement) :
        canonicalPhysicalInput M bounds (chart.symm (initial, rest)) = initial :=
      (canonicalProductCoordinates_fst M bounds (chart.symm (initial, rest))).symm.trans
        (congrArg Prod.fst (chart.apply_symm_apply (initial, rest)))
    rw [← physical,
      ← canonicalPhysicalInput_line M bounds (chart.symm (initial, frozen)) line,
      ← canonicalPhysicalInput_line M bounds (chart.symm (initial, 0)) line,
      inputRead frozen, inputRead 0]
  exact same.symm.trans good

end
end Boltzmann.HardSphere.Section14ActualAtomFreeWeight
