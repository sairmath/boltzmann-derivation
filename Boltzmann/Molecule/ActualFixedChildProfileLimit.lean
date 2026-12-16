module

public import Boltzmann.Molecule.ActualFixedChildJointPairing
public import Boltzmann.Molecule.ActualBothChildJointProfileLimit

/-!
# Actual first-fixed-child ordered profile consumer

The original molecule supplies joint L1 and the common limit. The literal
parent-F / child-XF / child-XX source uses independent actual chain/copy
laws, retaining ALL original fixed values, signed clocks and the SAME
compact joint test. No extra integrability or source equality is assumed.
This is the fixed-child counterpart to the already proved free-child
consumer, serving the joint-distribution interpretation of Proposition8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildProfileLimit

open Classical MeasureTheory Filter
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open ActualBothChildClassAllocation ActualBothChildSourceFactors
open ActualFixedChildJointSource ActualFixedChildJointPairing
open NonfullFixedCoordinateTransfer OriginalUnionStarSource
open scoped Topology ENNReal

noncomputable section

variable {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

/-- Finite ordered absolute pairing and both original joint limits for
the actual fixed-child source, with the original L1 premise DISCHARGED. -/
theorem finite_and_tendsto_fixedChildProfile_regularSource
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (generalCutOutputData data wf selection false).incidence.Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    let second := originalChildSelection data wf selection false childSelection
    let H := OriginalInput data wf selection childSelection d
    let state := fun input : H =>
      (allEdgeReader wf.linePathWellFormed selection second d input.1.2 input.1.1, input.2)
    let scaledVectors := fun (scale : ℝ) atom branch point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
    let scaledRadial := fun (scale : ℝ) atom radius => ENNReal.ofReal
      (scale * radialProfiles atom (scale * radius))
    let integrand := fun (scale : ℝ) (input : H) =>
      (bothChildOutputProduct data wf selection false presentations childSelection epsilon
        (scaledVectors scale) (scaledRadial scale) (state input)).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale →
      orderedAbsoluteIntegral data wf selection childSelection d (integrand scale) < ∞) ∧
    (∀ scale : ℝ, 0 < scale →
      orderedIntegral data wf selection childSelection d (integrand scale) =
        ∫ original, integrand scale original
          ∂originalInputMeasure data wf selection childSelection d) ∧
    Tendsto (fun scale : ℝ =>
      orderedIntegral data wf selection childSelection d (integrand scale))
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ =>
      orderedIntegral data wf selection childSelection d (integrand scale))
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro second H state scaledVectors scaledRadial integrand
  obtain ⟨originalL1, regularLimit, nonfullLimit⟩ :=
    ActualBothChildJointProfileLimit.integrable_and_tendsto_bothChildOutput_regularSource
      data wf selection false schedule presentations childSelection hd hepsilon Q hQ hcompact
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass
  have pairing (scale : ℝ) (positive : 0 < scale) :
      orderedIntegral data wf selection childSelection d (integrand scale) =
        ∫ original, integrand scale original
          ∂originalInputMeasure data wf selection childSelection d :=
    orderedIntegral_eq_original data wf selection childSelection d (originalL1 scale positive)
  have agreement :
      (fun scale : ℝ => orderedIntegral data wf selection childSelection d (integrand scale)) =ᶠ[atTop]
      (fun scale : ℝ => ∫ original, integrand scale original
        ∂originalInputMeasure data wf selection childSelection d) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
    exact pairing scale positive
  exact ⟨fun scale positive => orderedAbsoluteIntegral_lt_top
    data wf selection childSelection d (originalL1 scale positive), pairing,
    (tendsto_congr' agreement).mpr regularLimit,
    (tendsto_congr' agreement).mpr nonfullLimit⟩

end

end Boltzmann.Molecule.ActualFixedChildProfileLimit
