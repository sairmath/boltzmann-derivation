module

public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Radon characterization of the actual nonfull regular joint measure


Locked Definition 7.3 and Remark 7.4, printed64--65, retain a function
or distribution of ALL original fixed ends. The measure here is the
EXISTING nonfullFixedRegularJointMeasure on the exact joint carrier of
star-edge phases, real atom times and fixed-edge phases. No independent
fixed-volume factor is inserted into that singular measure.

Actual compact-test integrability supplies compact finiteness by a
continuous compact cutoff. Local finiteness and regularity are derived
in the unchanged finite-dimensional topology, for every natural dimension
and every real epsilon, including empty edge or atom subtypes.

For positive dimension and epsilon, the established literal common-scale
profile limit uniquely characterizes this positive Radon measure among
locally finite candidate measures. A fixed admissible profile family is
supplied explicitly; no existence or nonvacuity assumption is hidden.
Local finiteness is imposed only on the comparison candidate, not on the
actual source. No actual source identity or limit is assumed.

This is a JOINT compact-test characterization, not arbitrary measurable
input convergence, an ambient essential-norm trace theorem, or a
prescribed fixed-fiber law. It introduces no sharp-domain restriction,
fullness, all-C, time-window, normalization or physical-input premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullJointRadonCharacterization

open Classical MeasureTheory Set Filter TopologicalSpace
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped Topology CompactlySupported

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual nonfull joint measure is finite on each compact set,
derived from its existing compact-test integrability without fullness. -/
theorem isFiniteMeasureOnCompacts_nonfullFixedRegularJointMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsFiniteMeasureOnCompacts
      (nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon) := by
  classical
  letI : BorelSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change BorelSpace (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
      (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI : LocallyCompactSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change LocallyCompactSpace
      (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
        (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  constructor
  intro K hK
  obtain ⟨bump, onCompact, compactSupport, _, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      hK isOpen_univ (subset_univ K)
  have bumpIntegrable := integrable_nonfullFixedRegularJointMeasure_compact
    schedule hpath presentations epsilon bump bump.continuous
    (hasCompactSupport_def.mpr compactSupport)
  have oneIntegrable : IntegrableOn
      (fun _ : Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M => (1 : ℝ)) K
      (nonfullFixedRegularJointMeasure schedule presentations epsilon) :=
    bumpIntegrable.integrableOn.congr_fun onCompact hK.measurableSet
  simpa using (integrableOn_const_iff (C := (1 : ℝ))).mp oneIntegrable

/-- Actual local finiteness on the whole original star/time/fixed carrier;
no fixed marginal or conditional fiber is asserted locally finite. -/
theorem isLocallyFiniteMeasure_nonfullFixedRegularJointMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsLocallyFiniteMeasure
      (nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon) := by
  classical
  letI : LocallyCompactSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change LocallyCompactSpace
      (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
        (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI := isFiniteMeasureOnCompacts_nonfullFixedRegularJointMeasure
    (d := d) schedule hpath presentations epsilon
  infer_instance

/-- Regularity of the independently constructed positive joint measure,
with all original fixed labels and signed real clocks retained. -/
theorem regular_nonfullFixedRegularJointMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon).Regular := by
  classical
  letI : BorelSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change BorelSpace (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
      (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI : PseudoMetrizableSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change PseudoMetrizableSpace
      (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
        (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI : SigmaCompactSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change SigmaCompactSpace
      (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
        (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI := isLocallyFiniteMeasure_nonfullFixedRegularJointMeasure
    (d := d) schedule hpath presentations epsilon
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- The actual original-volume common-profile compact-test limits determine
the existing nonfull joint measure uniquely among locally finite measures.
The candidate regularity and the actual source limit are both derived. -/
theorem nonfullFixedRegularJointMeasure_unique_of_compactProfileLimits
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1)
    (candidate : Measure (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M))
    [IsLocallyFiniteMeasure candidate]
    (limits : ∀ Q : Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M → ℝ,
      Continuous Q → HasCompactSupport Q →
      Tendsto (fun scale : ℝ =>
        ∫ input, Q input *
          (definition73AllEdgeProfileFluxProduct presentations epsilon
            (definition73ScaledLocalResidualProfiles profiles scale)
            (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
          ∂((definition73RealAssociatedLebesgueVolume d M).prod
            (volume : Measure (Definition73FixedPhaseConfiguration d M))))
        atTop (𝓝 (∫ input, Q input ∂candidate))) :
    candidate = nonfullFixedRegularJointMeasure schedule presentations epsilon := by
  classical
  letI : BorelSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change BorelSpace (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
      (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI : LocallyCompactSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change LocallyCompactSpace
      (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
        (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI : PseudoMetrizableSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change PseudoMetrizableSpace
      (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
        (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI : SigmaCompactSpace (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) := by
    change SigmaCompactSpace
      (((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ)) ×
        (Definition73FixedEdge M → PhasePoint d))
    infer_instance
  letI : candidate.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure candidate
  letI := regular_nonfullFixedRegularJointMeasure
    (d := d) schedule hpath presentations epsilon
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro Q
  exact tendsto_nhds_unique
    (limits Q Q.continuous Q.hasCompactSupport)
    (tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact
      schedule hpath presentations hd hepsilon Q Q.continuous Q.hasCompactSupport
      profiles nonnegative compactProfiles unitMass)

end

end Boltzmann.Molecule.NonfullJointRadonCharacterization
