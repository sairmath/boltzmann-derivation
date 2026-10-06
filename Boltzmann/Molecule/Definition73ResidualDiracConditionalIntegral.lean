module

public import Boltzmann.Molecule.Definition73ResidualDiracRawBoundary
public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates

/-!
# Independent residual Dirac and the actual conditional integral

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the conditional integration variables in Proposition 7.5, especially
(7.13), printed pages 64--67. The independently defined simultaneous
strict residual-Dirac measure is transported to the original nonbottom
phase coordinates and all real atom times by the exact conditional chart.

The equality holds for every supplied tuple of all bottom phases, including
empty ends. It follows from the proved pointwise raw boundary comparison
and the exact restriction of the inverse all-edge history chart, not from
an ambient volume identity or an almost-everywhere bottom integral. Both
the no-regular-extension and unique-regular-extension cases are retained
with their actual mass. No existence or probability normalization is
assumed. Every real epsilon, natural dimension and empty atom case remains.

The inverse-chart lower-integral formula holds for every nonnegative test,
without measurability or finiteness hypotheses, because the chart is an
actual measurable equivalence. This is the regular unwindowed conditional
measure only: no physical indicator, exceptional grazing or endpoint
nullity, arbitrary fixed-end disintegration, replacement of singular
prefix measures by incoming volume, or full Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- At every actual bottom boundary, the existing conditional integration
fiber is the independent residual-Dirac measure in the exact original
nonbottom-phase and complete atom-time coordinates. -/
theorem definition75ConditionalIntegrationKernel_eq_residualDirac_comap
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom =
      (definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom).comap
        (definition73ConditionalHistoryMeasurableEquiv hpath presentations) := by
  have hdecode : Measurable
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)) :=
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      (measurable_const.prodMk measurable_id)
  have hcomposition : definition75RestrictIntegrationPhaseTime ∘
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)) =
        (definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm := by
    funext outputs
    exact (definition73ConditionalHistoryMeasurableEquiv_symm_eq_restrict_history
      hpath presentations bottom outputs).symm
  calc
    schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom =
        (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
          definition75RestrictIntegrationPhaseTime := by
      rw [definition75ConditionalIntegrationKernel,
        Kernel.map_apply _ measurable_definition75RestrictIntegrationPhaseTime]
    _ = ((definition73FixedBottomResidualDiracMeasure
          hpath presentations epsilon bottom).map
          (fun outputs ↦
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs))).map definition75RestrictIntegrationPhaseTime := by
      rw [schedule.definition73FixedBottomResidualDiracMeasure_map_state_eq_rawBottomBoundary
        hpath presentations epsilon bottom]
    _ = (definition73FixedBottomResidualDiracMeasure
          hpath presentations epsilon bottom).map
          (definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm := by
      rw [Measure.map_map measurable_definition75RestrictIntegrationPhaseTime hdecode,
        hcomposition]
    _ = (definition73FixedBottomResidualDiracMeasure
          hpath presentations epsilon bottom).comap
          (definition73ConditionalHistoryMeasurableEquiv hpath presentations) :=
      (definition73ConditionalHistoryMeasurableEquiv hpath presentations).map_symm

/-- Every nonnegative conditional observable has exactly the independent
residual-Dirac integral of its inverse-chart expression, including infinite
values and nonmeasurable tests; no conditional mass is divided out. -/
theorem lintegral_definition75ConditionalIntegrationKernel_eq_residualDirac
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (test : Definition75IntegrationPhaseTimeConfiguration d M → ℝ≥0∞) :
    ∫⁻ phaseTimes, test phaseTimes
        ∂schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom =
      ∫⁻ outputs,
        test ((definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  rw [schedule.definition75ConditionalIntegrationKernel_eq_residualDirac_comap
    hpath presentations epsilon bottom,
    ← (definition73ConditionalHistoryMeasurableEquiv hpath presentations).map_symm]
  exact lintegral_map_equiv test
    (definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
