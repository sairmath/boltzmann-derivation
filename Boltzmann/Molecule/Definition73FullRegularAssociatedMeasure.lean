module

public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates
public import Boltzmann.Molecule.Definition73ResidualDiracJointAssembly

/-!
# Regular associated measure on the original full real source carrier

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.6),
and the full-molecule integrations of Proposition 7.5, printed pages 64--67.
For an explicitly full molecule, the independent joint residual-Dirac
assembly is transported through the exact inverse history chart and the
exact inverse full-real star-edge chart. The resulting measure lives on
the original associated star-phase and real atom-time carrier, not on a
replacement output-history type or a nonnegative-time carrier.

The forward source chart recovers the actual scheduled regular all-edge
joint measure. S-finiteness and the lower-integral formula are derived
from the actual independent bottom kernel and the ordinary volume of
every bottom phase, including empty ends. No incoming-position volume
is substituted under a singular measure, no bottom is fixed or removed,
and zero fibers keep their actual zero mass.

This is explicitly a regular-only unwindowed measure. There is no factor
of epsilon, associated operator, time-domain indicator, probability
normalization, physical-indicator equality, exceptional grazing or
endpoint argument, or general fixed-end construction. Fullness is an
explicit hypothesis; every real epsilon, natural dimension, real atom
time and empty atom case is retained. The observable remains a function
on the original full real associated carrier throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

-- Use the same derived bottom enumeration as the independent assembly;
-- no volume or Haar instance is replaced.
attribute [local instance 2000] Fintype.ofFinite

/-- Transport the independent joint residual-Dirac measure to the original
full-molecule star-phase and real-time carrier, without an epsilon factor
or a time restriction. The two inverse charts are literal measurable maps. -/
def definition73FullRegularAssociatedMeasure
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measure (Definition73RealAssociatedVariables d M) :=
  (schedule.definition73ResidualDiracJointHistoryMeasure hpath presentations epsilon).map
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm ∘
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm)

/-- The original full-real source chart sends the constructed regular
measure to the actual scheduled all-edge joint measure, with equal mass. -/
theorem definition73FullRegularAssociatedMeasure_map_allEdge
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon).map
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull) =
      schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  have hdecode : Measurable
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (d := d) hfull).symm ∘
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable.comp
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable
  have hcomposition : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (d := d) hfull ∘
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm ∘
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm) =
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm := by
    funext history
    exact (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).apply_symm_apply
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history)
  rw [definition73FullRegularAssociatedMeasure,
    Measure.map_map
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable hdecode,
    hcomposition,
    schedule.definition73ResidualDiracJointHistoryMeasure_map_inverse hpath presentations epsilon]

/-- The actual independent assembly is s-finite, and its displayed
measurable image remains s-finite without any uniform mass assumption. -/
theorem sFinite_definition73FullRegularAssociatedMeasure
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    SFinite (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon) := by
  letI : SFinite (schedule.definition73ResidualDiracJointHistoryMeasure
      (d := d) hpath presentations epsilon) :=
    schedule.sFinite_definition73ResidualDiracJointHistoryMeasure hpath presentations epsilon
  unfold definition73FullRegularAssociatedMeasure
  infer_instance

/-- An original-carrier measurable nonnegative observable integrates first
against each actual independent residual-Dirac fiber, then ordinary volume
on every bottom phase. Infinite test values and zero fibers are retained. -/
theorem lintegral_definition73FullRegularAssociatedMeasure
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ input, Q input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon =
      ∫⁻ bottom, ∫⁻ outputs,
        Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs)))
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel
      (schedule.definition73ResidualDiracKernel (d := d) hpath presentations epsilon) :=
    schedule.isSFiniteKernel_definition73ResidualDiracKernel hpath presentations epsilon
  have hdecode : Measurable
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (d := d) hfull).symm ∘
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable.comp
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable
  rw [definition73FullRegularAssociatedMeasure, lintegral_map hQ hdecode,
    definition73ResidualDiracJointHistoryMeasure]
  exact Measure.lintegral_compProd
    (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
    (κ := schedule.definition73ResidualDiracKernel hpath presentations epsilon)
    (hQ.comp hdecode)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
