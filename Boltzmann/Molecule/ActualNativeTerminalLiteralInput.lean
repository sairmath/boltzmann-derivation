module

public import Boltzmann.Molecule.ActualNativeTerminalCanonicalPairing
public import Boltzmann.Molecule.ActualTerminalLiteralIntegral

/-!
# The actual ordered native terminal pairing and original literal input

Canonical profiles are constructed internally. The actual finite ordered
native vector partial-law pairing realizes the SAME existing positive
terminalDistributionMeasure, with all remaining terminal factors and the
original fixed tuple retained. Its equality to the old terminal pairing
at every positive common scale transports only compact continuous tests.

The original full-root Q_M and measurable event are evaluated by the old
proved exact positive-measure identity. No rough indicator passes through
a profile limit, no second Riesz measure is constructed, and no candidate
source, alignment, L1 or local-finiteness premise is added. Labels, layers,
initial links, signed clocks and original epsilon normalization are kept.
This is the actual native partial-law word's literal-input realization,
not an unweighted classical contact-kernel word or the complete legal
deletion/splitting statement of P8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeTerminalLiteralInput

open Classical MeasureTheory Filter Set
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualTerminalLiteralIntegral ActualNativeTerminalCanonicalPairing
open scoped ENNReal Topology CompactlySupported

noncomputable section

/-- All compact tests of the actual native terminal word and the literal
original Q_M indicator use ONE previously constructed positive joint measure.
The canonical profiles remove all caller profile-measurability/L1 premises. -/
theorem native_terminal_realization_and_literal_indicator
    {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
    (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    let phaseBump : ContDiffBump (0 : PhasePoint d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let realBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let vectors := fun (_ : data.incidence.Atom) (_ : Bool) => phaseBump.normed volume
    let radial := fun (_ : data.incidence.Atom) => realBump.normed volume
    let μ := terminalDistributionMeasure tree schedule presentations hd hepsilon vectors radial
      (fun _ _ point => phaseBump.nonneg_normed point)
      (fun _ radius => realBump.nonneg_normed radius)
      (fun _ _ => phaseBump.hasCompactSupport_normed)
      (fun _ => realBump.hasCompactSupport_normed)
      (fun _ _ => phaseBump.integral_normed)
      (fun _ => realBump.integral_normed)
    let literalQ := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
    (∀ Q : C_c(Definition73RealAssociatedVariables d data.incidence ×
        Definition73FixedPhaseConfiguration d data.incidence, ℝ),
      Tendsto (nativeTerminalProfilePairing tree presentations epsilon vectors radial Q)
        atTop (𝓝 (∫ joint, Q joint ∂μ))) ∧
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator (fun input => ENNReal.ofReal (literalQ input))) =
      ∫⁻ joint, event.indicator (fun input => ENNReal.ofReal (literalQ input)) joint.1 ∂μ := by
  intro phaseBump realBump vectors radial μ literalQ
  have original := terminal_realization_and_literal_indicator
    tree schedule presentations hd hepsilon vectors radial
    (fun _ _ point => phaseBump.nonneg_normed point)
    (fun _ radius => realBump.nonneg_normed radius)
    (fun _ _ => phaseBump.hasCompactSupport_normed)
    (fun _ => realBump.hasCompactSupport_normed)
    (fun _ _ => phaseBump.integral_normed)
    (fun _ => realBump.integral_normed)
    hfull lowest labels tau fA initialLinks event hevent
  refine ⟨?_, original.2⟩
  intro Q
  have native := native_canonical_pairing_eq_and_tendsto
    tree schedule presentations hd hepsilon Q
  apply (original.1 Q).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
  exact (native.1 scale positive).symm

end
end Boltzmann.Molecule.ActualNativeTerminalLiteralInput
