module

public import Boltzmann.Molecule.Definition73TerminalFixedTopRawSurface

/-!
# Reusable exact terminal raw-kernel chart integral

The existing terminalRawChart is identified with the original complete
terminal history equivalence applied to an EXPLICIT equal-count transport.
Every original bottom coordinate and the actual inverse-schedule index are
retained. This exposes the genuine raw backward kernel integral through
that already constructed chart, without any local contact law, atom-kind,
positive radius/dimension, or caller-supplied measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalRawChartIntegration

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixJoint RegularJointBackwardAssembly TerminalFixedTopRawSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

/-- The EXISTING chart is exactly the actual terminal history map after
the explicit same-count transport, not a second choice of raw decoder. -/
theorem terminalRawChart_eq_explicit_count_transport
    (last : index.val + 1 = M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M (index.val + 1)) :
    terminalRawChart schedule hpath presentations index last history =
      terminalStateMeasurableEquiv schedule hpath presentations
        (history.1, fun position => history.2 (Fin.cast last.symm position)) := by
  apply (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).injective
  rw [terminalRawChart_coordinates]
  change _ = definition73AtomOutputHistoryMeasurableEquiv hpath presentations
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
        (history.1, fun position => history.2 (Fin.cast last.symm position))))
  rw [MeasurableEquiv.apply_symm_apply,
    RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryTerminalMeasurableEquiv_symm_apply]

private theorem lintegral_prefix_count_transport (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) (same : count = M.atomCount)
    (top : Definition73LinePhaseConfiguration d M)
    (F : Definition73GrowingHistoryPrefix d M M.atomCount → ℝ≥0∞) :
    (∫⁻ history, F history
      ∂backwardPrefixKernel schedule hpath presentations epsilon M.atomCount le_rfl top) =
      ∫⁻ history, F (history.1, fun position => history.2 (Fin.cast same.symm position))
        ∂backwardPrefixKernel schedule hpath presentations epsilon count hcount top := by
  subst count
  rfl

/-- The actual raw backward source at EVERY supplied complete original
top has the existing exact terminal-chart integral. No surface or source
identity is assumed; all original raw coordinates remain in the SAME F. -/
theorem lintegral_backwardRegularStateKernel_terminalRawChart
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M)
    {F : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ state, F state ∂backwardRegularStateKernel schedule hpath presentations epsilon top) =
      ∫⁻ history, F (terminalRawChart schedule hpath presentations index last history)
        ∂backwardPrefixKernel schedule hpath presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) top := by
  rw [backwardRegularStateKernel_apply,
    lintegral_map hF (terminalStateMeasurableEquiv schedule hpath presentations).measurable]
  rw [lintegral_prefix_count_transport schedule hpath presentations epsilon
    (index.val + 1) (Nat.succ_le_of_lt index.isLt) last top]
  apply lintegral_congr
  intro history
  rw [terminalRawChart_eq_explicit_count_transport]

end

end Boltzmann.Molecule.TerminalRawChartIntegration
