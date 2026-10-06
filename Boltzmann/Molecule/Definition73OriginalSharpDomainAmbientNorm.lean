module

public import Boltzmann.Molecule.Definition73OpenSharpDomainAmbientNorm
public import Boltzmann.Molecule.Definition73NonfullFixedJointVolume
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The original sharp-domain compact test and its own ambient norm



Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed
64--65, and Proposition 9.3(1), printed 78--79. The original strict time
domain is open. Native star/time times ALL-fixed volume is positive on
every nonempty open set. Compact continuity therefore bounds the SAME
sharp-domain test pointwise by its own finite ambient L-infinity norm.

The original all-edge/time test is the literal pullback through the
existing nonfull fixed-coordinate chart. Its ambient norm equals the
displayed joint-coordinate norm by the proved scalar-one volume chart.
Every original fixed label and real clock is retained. No source measure,
ambient-AE restriction to a singular source, representative replacement,
finite-volume premise or physical Delta interpretation is involved.
This is the continuous compact test subclass with its exact sharp-D
indicator, not an assertion about arbitrary measurable representatives.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalSharpDomainAmbientNorm

open Classical MeasureTheory Set NonfullFixedCoordinateTransfer
open scoped ENNReal

noncomputable section

/-- The literal sharp-D compact joint test has finite ambient L-infinity
norm, bounds its SAME pullback at every original raw state, and has exactly
the same norm in the original all-edge/time ambient coordinates. -/
theorem memLp_pointwise_bound_and_raw_norm_eq
    (d : ℕ) (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let ambient := (definition73RealAssociatedLebesgueVolume d M).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d M))
    let event := {input : Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M |
      input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}
    let sharpQ := event.indicator Q
    let rawQ := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      sharpQ (nonfullFixedCoordinateMeasurableEquiv state)
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    MemLp sharpQ ∞ ambient ∧
      (∀ state, |rawQ state| ≤ lpNorm sharpQ ∞ ambient) ∧
      lpNorm rawQ ∞ rawAmbient = lpNorm sharpQ ∞ ambient := by
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let ambient := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let event : Set X := {input |
    input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ : X → ℝ := event.indicator Q
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let rawQ : Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    fun state => sharpQ (chart state)
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  change MemLp sharpQ ∞ ambient ∧
    (∀ state, |rawQ state| ≤ lpNorm sharpQ ∞ ambient) ∧
    lpNorm rawQ ∞ rawAmbient = lpNorm sharpQ ∞ ambient
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : Measure.IsOpenPosMeasure (volume : Measure (PhasePoint d)) := by
    change Measure.IsOpenPosMeasure
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73StarPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : Measure.IsOpenPosMeasure
      (volume : Measure (Definition73StarPhaseConfiguration d M)) := by
    rw [volume_pi]
    infer_instance
  letI : Measure.IsOpenPosMeasure
      (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    rw [volume_pi]
    infer_instance
  letI : Measure.IsOpenPosMeasure (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [volume_pi]
    infer_instance
  letI : Measure.IsOpenPosMeasure ambient := by
    change Measure.IsOpenPosMeasure
      (((volume : Measure (Definition73StarPhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M)))
    infer_instance
  have eventOpen : IsOpen event :=
    (isOpen_definition73RealAssociatedTimeDomain layers tau).preimage
      (continuous_snd.comp continuous_fst)
  have bounded := OpenSharpDomainAmbientNorm.memLp_and_indicator_abs_le_lpNorm_of_compact
    ambient event eventOpen Q continuousQ compactQ
  have chartVolume : MeasurePreserving chart rawAmbient ambient :=
    NonfullFixedJointVolume.measurePreserving_nonfullFixedCoordinateMeasurableEquiv d M
  have rawMem : MemLp rawQ ∞ rawAmbient := bounded.1.comp_measurePreserving chartVolume
  have normEq : eLpNorm rawQ ∞ rawAmbient = eLpNorm sharpQ ∞ ambient :=
    eLpNorm_comp_measurePreserving (f := chart) (g := sharpQ) (p := ∞)
      (μ := rawAmbient) (ν := ambient) bounded.1.aestronglyMeasurable chartVolume
  refine ⟨bounded.1, (fun state => bounded.2 (chart state)), ?_⟩
  calc
    lpNorm rawQ ∞ rawAmbient = (eLpNorm rawQ ∞ rawAmbient).toReal :=
      (toReal_eLpNorm (f := rawQ) (p := ∞) (μ := rawAmbient)
        rawMem.aestronglyMeasurable).symm
    _ = (eLpNorm sharpQ ∞ ambient).toReal := congrArg ENNReal.toReal normEq
    _ = lpNorm sharpQ ∞ ambient :=
      toReal_eLpNorm (f := sharpQ) (p := ∞) (μ := ambient) bounded.1.aestronglyMeasurable

end

end Boltzmann.Molecule.OriginalSharpDomainAmbientNorm
