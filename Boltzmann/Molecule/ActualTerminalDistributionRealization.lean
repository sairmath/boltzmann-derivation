module

public import Boltzmann.Molecule.ActualTerminalNormalizedProfile
public import Boltzmann.Molecule.NonfullJointRadonCharacterization

/-!
# Positive joint realization of the actual complete terminal product

For P8.14 / Remark 8.15 and the cutting-tree step of P8.18, the functional
is the common limit of the actual ordered normalized terminal profiles.
Its positive Riesz measure is constructed and identified with the SAME
original normalized joint regular source. Local finiteness and test
pairing are proved, not supplied as candidate-measure assumptions.

All original fixed phases, signed clocks, complete terminal components,
local radial factors and each terminal's original epsilon factor remain.
No rough-indicator profile limit or every-fixed classical kernel is used.
The literal-input consumer uses the measure identity; canonical terminal
kernel alignment and legal deletion/splitting remain separate steps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalDistributionRealization

open Classical MeasureTheory Filter Set TopologicalSpace
open ActualProfileCutTree ActualTerminalClassStarSource
open ActualTerminalOrderedJointPairing ActualTerminalNormalization
open ActualTerminalNormalizedProfile NonfullFixedCoordinateTransfer
open NonfullJointRadonCharacterization
open scoped Topology ENNReal CompactlySupported

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
variable (tree : CutTree data wf)

local notation "Joint" => Definition73RealAssociatedVariables d data.incidence ×
  Definition73FixedPhaseConfiguration d data.incidence

private instance jointBorel : BorelSpace (Joint) := by
  change BorelSpace (((Definition73StarEdge data.incidence → PhasePoint d) ×
    (data.incidence.Atom → ℝ)) × (Definition73FixedEdge data.incidence → PhasePoint d))
  infer_instance

private instance jointLocallyCompact : LocallyCompactSpace (Joint) := by
  change LocallyCompactSpace (((Definition73StarEdge data.incidence → PhasePoint d) ×
    (data.incidence.Atom → ℝ)) × (Definition73FixedEdge data.incidence → PhasePoint d))
  infer_instance

private instance jointPseudoMetrizable : PseudoMetrizableSpace (Joint) := by
  change PseudoMetrizableSpace (((Definition73StarEdge data.incidence → PhasePoint d) ×
    (data.incidence.Atom → ℝ)) × (Definition73FixedEdge data.incidence → PhasePoint d))
  infer_instance

/-- Independently ordered actual terminal factors, not a target-measure
integral at positive scale. ALL original fixed coordinates remain outermost. -/
def terminalProfilePairing
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (Q : Joint → ℝ) (scale : ℝ) : ℝ :=
  let scaledVectors := fun atom branch point => ENNReal.ofReal
    (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
  let scaledRadial := fun atom radius => ENNReal.ofReal
    (scale * radialProfiles atom (scale * radius))
  orderedIntegral tree d (fun input : OriginalInput tree d =>
    (normalizedTerminalOutputProduct tree d presentations epsilon scaledVectors scaledRadial
      input.1.2 (starReader tree d input.1.1, input.2)).toReal *
    Q (nonfullFixedCoordinateMeasurableEquiv
      (allEdgeReader tree d input.1.2 input.1.1, input.2)))

def terminalProfileLimit
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ) (Q : Joint → ℝ) : ℝ :=
  limUnder atTop (terminalProfilePairing tree presentations epsilon vectorProfiles radialProfiles Q)

variable (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
  (radialProfiles : data.incidence.Atom → ℝ → ℝ)
  (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
  (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
  (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
  (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
  (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
  (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)

local notation "μ" => ENNReal.ofReal
  (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
    nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon

include wf in
private theorem normalizedFinite : IsFiniteMeasureOnCompacts (μ) := by
  letI := isFiniteMeasureOnCompacts_nonfullFixedRegularJointMeasure
    (d := d) schedule wf.linePathWellFormed presentations epsilon
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top

include wf in
private theorem normalizedRegular : (μ).Regular := by
  letI := regular_nonfullFixedRegularJointMeasure
    (d := d) schedule wf.linePathWellFormed presentations epsilon
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

include hd hepsilon vectorNonnegative radialNonnegative vectorCompact radialCompact
  vectorMass radialMass

/-- Actual compact-test pairing from the proved whole-tree source limit. -/
theorem tendsto_terminalProfilePairing (Q : C_c(Joint, ℝ)) :
    Tendsto (terminalProfilePairing tree presentations epsilon vectorProfiles radialProfiles Q)
      atTop (𝓝 (∫ input, Q input ∂μ)) := by
  have result := integrable_finite_and_tendsto_terminalNormalizedProfile_regularSource
    tree schedule presentations hd hepsilon
    (fun state => Q (nonfullFixedCoordinateMeasurableEquiv state))
    (Q.continuous.comp continuous_nonfullFixedCoordinateMeasurableEquiv)
    (hasCompactSupport_nonfullFixedCoordinatePullback Q.hasCompactSupport)
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass
  have limit := result.2.2
  change Tendsto (terminalProfilePairing tree presentations epsilon vectorProfiles radialProfiles Q)
    atTop (𝓝 (∫ input : Joint,
      Q (nonfullFixedCoordinateMeasurableEquiv
        ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input))
      ∂μ)) at limit
  simpa only [MeasurableEquiv.apply_symm_apply] using limit

theorem terminalProfileLimit_eq_integral (Q : C_c(Joint, ℝ)) :
    terminalProfileLimit tree presentations epsilon vectorProfiles radialProfiles Q =
      ∫ input, Q input ∂μ :=
  (tendsto_terminalProfilePairing tree schedule presentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass Q).limUnder_eq

/-- Positive linearity of the actual limit; the target integral is not
the definition of the functional's values. -/
def terminalLimitPositiveLinearMap : C_c(Joint, ℝ) →ₚ[ℝ] ℝ := by
  letI := normalizedFinite (wf := wf) (d := d) schedule presentations (epsilon := epsilon)
  let integralMap : C_c(Joint, ℝ) →ₚ[ℝ] ℝ :=
    CompactlySupportedContinuousMap.integralPositiveLinearMap (μ)
  have agreement (Q : C_c(Joint, ℝ)) :
      terminalProfileLimit tree presentations epsilon vectorProfiles radialProfiles Q =
        integralMap Q :=
    terminalProfileLimit_eq_integral tree schedule presentations hd hepsilon
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass Q
  refine PositiveLinearMap.mk₀
    { toFun := fun Q => terminalProfileLimit tree presentations epsilon vectorProfiles radialProfiles Q
      map_add' := ?_
      map_smul' := ?_ } ?_
  · intro Q R
    rw [agreement, agreement, agreement]
    exact map_add integralMap Q R
  · intro scalar Q
    rw [agreement, agreement]
    exact map_smul integralMap scalar Q
  · intro Q hQ
    change 0 ≤ terminalProfileLimit tree presentations epsilon vectorProfiles radialProfiles Q
    rw [agreement]
    exact integralMap.map_nonneg hQ

/-- Positive measure constructed from the actual ordered terminal limit. -/
def terminalDistributionMeasure : Measure (Joint) :=
  RealRMK.rieszMeasure (terminalLimitPositiveLinearMap tree schedule presentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass)

/-- The full-tree limit's Riesz measure equals the original normalized
joint source. Both regularity and finiteness are proved before uniqueness. -/
theorem terminalDistributionMeasure_eq_original :
    terminalDistributionMeasure tree schedule presentations hd hepsilon vectorProfiles radialProfiles
      vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass = μ := by
  letI := normalizedFinite (wf := wf) (d := d) schedule presentations (epsilon := epsilon)
  letI := normalizedRegular (wf := wf) (d := d) schedule presentations (epsilon := epsilon)
  have functionals :
      terminalLimitPositiveLinearMap tree schedule presentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass =
      CompactlySupportedContinuousMap.integralPositiveLinearMap (μ) := by
    apply PositiveLinearMap.ext
    intro Q
    exact terminalProfileLimit_eq_integral tree schedule presentations hd hepsilon
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass Q
  unfold terminalDistributionMeasure
  rw [functionals]
  exact RealRMK.rieszMeasure_integralPositiveLinearMap

/-- The actual constructed measure is locally finite, not an extra input. -/
theorem locallyFinite_terminalDistributionMeasure :
    IsLocallyFiniteMeasure (terminalDistributionMeasure tree schedule presentations hd hepsilon
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass) := by
  letI := normalizedFinite (wf := wf) (d := d) schedule presentations (epsilon := epsilon)
  rw [terminalDistributionMeasure_eq_original]
  infer_instance

theorem regular_terminalDistributionMeasure :
    (terminalDistributionMeasure tree schedule presentations hd hepsilon
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass).Regular := by
  rw [terminalDistributionMeasure_eq_original]
  exact normalizedRegular (wf := wf) (d := d) schedule presentations (epsilon := epsilon)

/-- Compact tests realize the SAME constructed positive joint measure. -/
theorem tendsto_terminalProfilePairing_realization (Q : C_c(Joint, ℝ)) :
    Tendsto (terminalProfilePairing tree presentations epsilon vectorProfiles radialProfiles Q)
      atTop (𝓝 (∫ input, Q input ∂terminalDistributionMeasure tree schedule presentations
        hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass)) := by
  rw [terminalDistributionMeasure_eq_original]
  exact tendsto_terminalProfilePairing tree schedule presentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass Q

end

end Boltzmann.Molecule.ActualTerminalDistributionRealization
