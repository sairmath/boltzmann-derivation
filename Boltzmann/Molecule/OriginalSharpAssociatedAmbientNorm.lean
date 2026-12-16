module

public import Boltzmann.Molecule.Definition73OpenSharpDomainAmbientNorm
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The original associated sharp test has its own pointwise ambient bound


Locked Definition7.3/Remark7.4 and Proposition9.2(2)/(4), printed64--65/77--78.
The original star-edge/time coordinates carry their native ambient volume.
That measure is positive on nonempty open sets, including empty carriers.
The literal open-D restriction of a continuous compact base test is bounded
EVERYWHERE by its OWN finite ambient norm. No source measure or ambient-AE
restriction is used. In particular this supplies a genuine pointwise input
to the existing full regular-source estimates without changing coordinates,
adding a fixed tuple, assuming fullness, or changing the original test.
This is a continuous-compact subclass, not arbitrary measurable trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalSharpAssociatedAmbientNorm

open MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The SAME original sharp test is bounded at every associated input by
its finite native ambient norm, without supplying a numerical bound. -/
theorem memLp_and_pointwise_bound
    (d : ℕ) (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let ambient := definition73RealAssociatedLebesgueVolume d M
    let sharpQ := {input : Definition73RealAssociatedVariables d M |
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    MemLp sharpQ ∞ ambient ∧
      ∀ input, |sharpQ input| ≤ lpNorm sharpQ ∞ ambient := by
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
  letI : Measure.IsOpenPosMeasure
      (volume : Measure (Definition73StarPhaseConfiguration d M)) := by
    rw [volume_pi]
    infer_instance
  letI : Measure.IsOpenPosMeasure (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [volume_pi]
    infer_instance
  letI : Measure.IsOpenPosMeasure (definition73RealAssociatedLebesgueVolume d M) := by
    change Measure.IsOpenPosMeasure
      ((volume : Measure (Definition73StarPhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M)))
    infer_instance
  exact OpenSharpDomainAmbientNorm.memLp_and_indicator_abs_le_lpNorm_of_compact
    (definition73RealAssociatedLebesgueVolume d M) _
    ((isOpen_definition73RealAssociatedTimeDomain layers tau).preimage continuous_snd)
    Q continuousQ compactQ

end

end Boltzmann.Molecule.OriginalSharpAssociatedAmbientNorm
