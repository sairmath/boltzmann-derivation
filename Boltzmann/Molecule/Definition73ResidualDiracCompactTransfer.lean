module

public import Boltzmann.Molecule.Definition73ResidualDiracJointCompactIntegral
public import Boltzmann.Molecule.Definition73ResidualDiracCoordinateTopology
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Compact residual-Dirac tests in the original associated coordinates

Locked source: arXiv:2408.07818v3, the complete Definition 7.3,
Remark 7.4, Proposition 7.5 proof, and Remarks 7.6--7.7, printed
pages 64--67. Continuous compact real observables are integrable for
the existing all-edge regular joint measure and, for full molecules,
the existing original full-real associated measure.

The original history and full-real measurable equivalences are proved
homeomorphisms in the imported topology module. Thus their exact inverse
pullbacks preserve BOTH continuity and compact support. Joint residual-
Dirac integrability is proved first, then transported by the actual
measure identities. It is not supplied as a premise, inferred merely
from measurability, or obtained by replacing the singular measure with
ambient volume. Every original bottom coordinate remains integrated.

The bare-measure formulas have no epsilon prefactor. A final corollary
retains the existing literal prefactor of the regular associated functional.
All real diameters, natural dimensions, empty carriers, and complete real
atom times remain. Fullness is used only for the original star-edge chart.
No unrestricted Delta, time-window, or physical-indicator identity is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A compact continuous test on the actual all-edge/time carrier is
integrable for the existing scheduled regular joint measure, without fullness. -/
theorem integrable_definition73ScheduledRegularJointMeasure_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    Integrable Q (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) := by
  let chart := (definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations).symm
  have pullback := integrable_definition73ResidualDiracJointHistoryMeasure_compact
    schedule hpath presentations epsilon (fun history => Q (chart history))
    (continuous_definition73HistoryPullback hpath presentations hQ)
    (hasCompactSupport_definition73HistoryPullback hpath presentations hcompact)
  rw [← schedule.definition73ResidualDiracJointHistoryMeasure_map_inverse
    hpath presentations epsilon]
  exact (integrable_map_equiv chart Q).mpr pullback

/-- The all-edge Bochner integral equals the actual iterated residual
fiber integral under original bottom volume; L1 is derived from compactness. -/
theorem integral_definition73ScheduledRegularJointMeasure_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    (∫ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs, Q
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs))
          ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  rw [← schedule.definition73ResidualDiracJointHistoryMeasure_map_inverse
    hpath presentations epsilon, integral_map_equiv]
  exact integral_definition73ResidualDiracJointHistoryMeasure_compact
    schedule hpath presentations epsilon _
    (continuous_definition73HistoryPullback hpath presentations hQ)
    (hasCompactSupport_definition73HistoryPullback hpath presentations hcompact)

/-- On a full molecule's ORIGINAL star-phase/real-time carrier, compact
continuous real tests are L1 for the unchanged associated regular measure. -/
theorem integrable_definition73FullRegularAssociatedMeasure_compact
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon) := by
  let chart := (definition73AtomOutputHistoryMeasurableEquiv
      (d := d) hpath presentations).symm.trans
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
  have pullback := integrable_definition73ResidualDiracJointHistoryMeasure_compact
    schedule hpath presentations epsilon (fun history => Q (chart history))
    (continuous_definition73FullRealHistoryPullback hfull hpath presentations hQ)
    (hasCompactSupport_definition73FullRealHistoryPullback hfull hpath presentations hcompact)
  change Integrable Q
    ((schedule.definition73ResidualDiracJointHistoryMeasure hpath presentations epsilon).map chart)
  exact (integrable_map_equiv chart Q).mpr pullback

/-- The original-coordinate Bochner integral is exactly the ordinary
bottom-volume integral of its true residual-Dirac fibers. No integrability
or pointwise unit-mass premise is retained. -/
theorem integral_definition73FullRegularAssociatedMeasure_compact
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon) =
      ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs,
          Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)))
          ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  let chart := (definition73AtomOutputHistoryMeasurableEquiv
      (d := d) hpath presentations).symm.trans
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
  change (∫ input, Q input
    ∂(schedule.definition73ResidualDiracJointHistoryMeasure hpath presentations epsilon).map chart) = _
  rw [integral_map_equiv]
  exact integral_definition73ResidualDiracJointHistoryMeasure_compact
    schedule hpath presentations epsilon _
    (continuous_definition73FullRealHistoryPullback hfull hpath presentations hQ)
    (hasCompactSupport_definition73FullRealHistoryPullback hfull hpath presentations hcompact)

/-- The existing regular associated functional's literal epsilon prefactor
is retained, with its former L1 premise discharged for compact tests. -/
theorem definition73FullRegularAssociatedIntegral_eq_iterated_compact
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q =
      definition73AssociatedEpsilonFactor d M epsilon *
        ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
          ∫ outputs,
            Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
              ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
                (bottom, outputs)))
            ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
  rw [integral_definition73FullRegularAssociatedMeasure_compact
    schedule hfull hpath presentations epsilon Q hQ hcompact]

end

end Boltzmann.Molecule
