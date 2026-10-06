module

public import Boltzmann.Molecule.ActualTerminalNativeOrderedPairing
public import Boltzmann.Molecule.ActualTerminalPairingMeasurability
public import Boltzmann.Molecule.ActualTerminalDistributionRealization
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Actual native terminal word with the SAME original compact joint limit

The independent native vector laws are inserted in the literal complete
terminal order, with all original fixed parameters outside. The complete
remaining profile test is retained at every update. The original joint L1
and joint measurability are proved for the actual canonical profiles, not
required as new source or convergence assumptions. All original epsilon
factors and signed clocks remain. Only the already-established common
scale tends to infinity; no child-specific limit is exchanged.

This removes the ordered native partial-law substitution premise. It does
not identify a different printed bottom anchor, complete arbitrary legal
operation-tree carriers, or prove the Section 9 operator bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeTerminalCanonicalPairing

open Classical MeasureTheory Filter
open ActualProfileCutTree ActualTerminalClassStarSource ActualTerminalNormalization
open ActualTerminalOrderedJointPairing ActualTerminalNormalizedProfile
open ActualTerminalDistributionRealization NonfullFixedCoordinateTransfer
open ActualTerminalNativeOrderedPairing ActualTerminalPairingMeasurability
open scoped Topology ENNReal CompactlySupported

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

/-- Actual nested native-law integration of every inherited terminal factor.
This is not defined as the target source-measure integral. -/
def nativeTerminalProfilePairing
    (tree : CutTree data wf)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radial : data.incidence.Atom → ℝ → ℝ)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ) (scale : ℝ) : ℝ :=
  let scaledVectors := fun atom branch point => ENNReal.ofReal
    (scale ^ Module.finrank ℝ (PhasePoint d) * vectors atom branch (scale • point))
  let scaledRadial := fun atom radius => ENNReal.ofReal
    (scale * radial atom (scale * radius))
  nativeOrderedIntegral tree d (fun input : OriginalInput tree d =>
    (normalizedTerminalOutputProduct tree d presentations epsilon scaledVectors scaledRadial
      input.1.2 (starReader tree d input.1.1, input.2)).toReal *
    Q (nonfullFixedCoordinateMeasurableEquiv
      (allEdgeReader tree d input.1.2 input.1.1, input.2)))

/-- The actual canonical native word equals the existing complete terminal
pairing at every positive scale and therefore has its SAME original joint
limit. Its genuine L1 and measurable continuation are discharged internally. -/
theorem native_canonical_pairing_eq_and_tendsto
    (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : C_c(Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence, ℝ)) :
    let phaseBump : ContDiffBump (0 : PhasePoint d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let realBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let vectors := fun (_ : data.incidence.Atom) (_ : Bool) => phaseBump.normed volume
    let radial := fun (_ : data.incidence.Atom) => realBump.normed volume
    (∀ scale : ℝ, 0 < scale →
      nativeTerminalProfilePairing tree presentations epsilon vectors radial Q scale =
        terminalProfilePairing tree presentations epsilon vectors radial Q scale) ∧
    Tendsto (nativeTerminalProfilePairing tree presentations epsilon vectors radial Q)
      atTop (𝓝 (∫ input, Q input
        ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
          nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro phaseBump realBump vectors radial
  have original := integrable_finite_and_tendsto_terminalNormalizedProfile_regularSource
    tree schedule presentations hd hepsilon
    (fun state => Q (nonfullFixedCoordinateMeasurableEquiv state))
    (Q.continuous.comp continuous_nonfullFixedCoordinateMeasurableEquiv)
    (hasCompactSupport_nonfullFixedCoordinatePullback Q.hasCompactSupport)
    vectors radial
    (fun _ _ point => phaseBump.nonneg_normed point)
    (fun _ radius => realBump.nonneg_normed radius)
    (fun _ _ => phaseBump.hasCompactSupport_normed)
    (fun _ => realBump.hasCompactSupport_normed)
    (fun _ _ => phaseBump.integral_normed)
    (fun _ => realBump.integral_normed)
  have equal (scale : ℝ) (positive : 0 < scale) :
      nativeTerminalProfilePairing tree presentations epsilon vectors radial Q scale =
        terminalProfilePairing tree presentations epsilon vectors radial Q scale := by
    unfold nativeTerminalProfilePairing terminalProfilePairing
    apply nativeOrderedIntegral_eq_orderedIntegral
    · exact measurable_terminalProfilePairing_integrand tree presentations epsilon
        vectors radial Q
        (fun _ _ => phaseBump.continuous_normed.measurable)
        (fun _ => realBump.continuous_normed.measurable)
        Q.continuous.measurable scale
    · exact (original.1 scale positive).1
  refine ⟨equal, ?_⟩
  have limit := tendsto_terminalProfilePairing tree schedule presentations hd hepsilon
    vectors radial
    (fun _ _ point => phaseBump.nonneg_normed point)
    (fun _ radius => realBump.nonneg_normed radius)
    (fun _ _ => phaseBump.hasCompactSupport_normed)
    (fun _ => realBump.hasCompactSupport_normed)
    (fun _ _ => phaseBump.integral_normed)
    (fun _ => realBump.integral_normed) Q
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
  exact (equal scale positive).symm

end
end Boltzmann.Molecule.ActualNativeTerminalCanonicalPairing
