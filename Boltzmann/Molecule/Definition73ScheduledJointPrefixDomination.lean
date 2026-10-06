module

public import Boltzmann.Molecule.Definition73GrowingFuturePrefixDomination
public import Boltzmann.Molecule.Definition73GrowingRegularIntegral

/-!
# The full regular joint law projected to an actual stopped prefix

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4(1)
and the finite construction in Proposition 7.5, printed pages 64--67.
The completed growing construction reconstructs the actual raw all-edge
and real-time boundary kernel exactly. Reading an earlier full output
prefix after reconstruction is the literal finite-index truncation.

The already proved EVERY-bottom future-prefix inequality therefore
integrates against ordinary volume on ALL original bottom ends. The
result bounds the actual scheduled regular joint measure's prefix image
by the kernel stopped at that same count, with the same bottom seed
measure. Future zero fibers can remove mass, so this is an inequality,
not a future/stopped marginal identity or a Markov normalization.

All real diameters, natural dimensions, empty and terminal prefixes,
empty atom carriers, original bottom ends and stored real output times
remain. No time-domain, contact, injectivity, positive-radius, fullness,
input-independence or finite-mass premise is introduced. This bridge
does not itself prove an adjacent-time nullity or a physical assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

-- Retain the actual finite instance used in the existing bottom volume.
attribute [local instance 2000] Fintype.ofFinite

/-- The actual full joint law, read through an earlier complete output
prefix, is dominated by that stopped growing law integrated over the SAME
ordinary ALL-bottom phase volume. No future mass is restored. -/
theorem definition73ScheduledRegularJointMeasure_map_prefix_le
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {count : ℕ} (hcount : count ≤ M.atomCount) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
        (schedule.definition73GrowingHistoryPrefixProjection hcount ∘
          definition73AtomOutputHistoryMeasurableEquiv hpath presentations) ≤
      schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count hcount ∘ₘ
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  let chart := definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations
  let terminal := schedule.definition73GrowingHistoryTerminalMeasurableEquiv (d := d)
  let reader := schedule.definition73GrowingHistoryPrefixProjection hcount ∘ chart
  let reconstruct := chart.symm ∘ terminal.symm
  have measurableReader : Measurable reader :=
    (schedule.measurable_definition73GrowingHistoryPrefixProjection hcount).comp chart.measurable
  have measurableReconstruct : Measurable reconstruct :=
    chart.symm.measurable.comp terminal.symm.measurable
  have readerReconstruct :
      reader ∘ reconstruct = definition73GrowingHistoryTruncation hcount := by
    funext outputs
    change schedule.definition73GrowingHistoryPrefixProjection hcount
      (chart (chart.symm (terminal.symm outputs))) = _
    rw [chart.apply_symm_apply]
    have smaller := definition73GrowingHistoryTruncation_prefixProjection
      schedule hcount (Nat.le_refl M.atomCount) (terminal.symm outputs)
    change definition73GrowingHistoryTruncation hcount
        (terminal (terminal.symm outputs)) =
      schedule.definition73GrowingHistoryPrefixProjection
        (Nat.le_trans hcount (Nat.le_refl M.atomCount)) (terminal.symm outputs) at smaller
    rw [terminal.apply_symm_apply] at smaller
    exact smaller.symm
  have fibers (bottom : Definition73BottomEndPhaseConfiguration d M) :
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map reader ≤
        schedule.definition73GrowingHistoryPrefixKernel
          hpath presentations epsilon count hcount bottom := by
    have reconstruction := congrArg
      (fun kernel : Kernel (Definition73BottomEndPhaseConfiguration d M)
        (Definition73AllEdgeRealAssociatedVariables d M) ↦ kernel bottom)
      (schedule.definition73GrowingHistoryPrefixKernel_terminal_map_state
        (d := d) hpath presentations epsilon)
    change ((schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon
        M.atomCount (Nat.le_refl M.atomCount)).map reconstruct) bottom =
      schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom at reconstruction
    rw [Kernel.map_apply _ measurableReconstruct] at reconstruction
    rw [← reconstruction, Measure.map_map measurableReader measurableReconstruct,
      readerReconstruct]
    exact schedule.definition73GrowingHistoryPrefixKernel_map_truncation_le
      hpath presentations epsilon hcount (Nat.le_refl M.atomCount) bottom
  change ((schedule.definition73RawBottomBoundaryKernel presentations epsilon) ∘ₘ
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).map reader ≤
    schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count hcount ∘ₘ
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
  rw [Measure.map_comp _ _ measurableReader]
  apply Measure.le_iff.mpr
  intro event measurableEvent
  rw [Measure.bind_apply measurableEvent (Kernel.aemeasurable _),
    Measure.bind_apply measurableEvent (Kernel.aemeasurable _)]
  apply lintegral_mono
  intro bottom
  dsimp only
  rw [Kernel.map_apply _ measurableReader]
  exact fibers bottom event

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
