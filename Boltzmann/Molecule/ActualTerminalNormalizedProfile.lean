module

public import Boltzmann.Molecule.ActualTerminalProfileSourceLimit
public import Boltzmann.Molecule.ActualTerminalOrderedJointPairing
public import Boltzmann.Molecule.ActualTerminalNormalization

/-!
# Independently normalized actual complete-terminal profile pairing

Every actual terminal carries its own original integer-power epsilon factor,
literal inherited profile and printed flux. Their product equals the single
original coefficient times the proved whole-tree profile product. All original
fixed values are integrated outermost; signed clocks stay in terminal blocks.

The SAME compact signed Q uses the genuine original source. C1978 supplies
joint L1 and both common limits, C1979 supplies the exact signed ordered
pairing and finite absolute pairing, and C1980 supplies the original scalar.
No L1, source alignment, terminal-limit or domination premise is introduced.
The norm bound is the actual original L1 bound, not a Section 6 estimate.

This is the compact-test normalized common-limit consumer, not an equality
of positive-scale profiles with a singular source, indicator convergence,
canonical native terminal-kernel alignment or full Proposition 8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNormalizedProfile

open Classical MeasureTheory Filter
open ActualProfileCutTree ActualTerminalClassStarSource ActualTerminalSourceFactors
open ActualTerminalProfileSourceLimit ActualTerminalOrderedJointPairing
open ActualTerminalNormalization NonfullFixedCoordinateTransfer
open scoped Topology ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

/-- The literal independently normalized terminal product has joint L1,
finite ordered absolute pairing, its original L1 norm bound, and both
original normalized regular-source limits. All L1 premises are discharged. -/
theorem integrable_finite_and_tendsto_terminalNormalizedProfile_regularSource
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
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
    let H := OriginalInput tree d
    let state := fun input : H =>
      (allEdgeReader tree d input.1.2 input.1.1, input.2)
    let scaledVectors := fun (scale : ℝ) atom branch point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
    let scaledRadial := fun (scale : ℝ) atom radius => ENNReal.ofReal
      (scale * radialProfiles atom (scale * radius))
    let integrand := fun (scale : ℝ) (input : H) =>
      (normalizedTerminalOutputProduct tree d presentations epsilon
        (scaledVectors scale) (scaledRadial scale)
          input.1.2 (starReader tree d input.1.1, input.2)).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale →
      Integrable (integrand scale) (sourceMeasure tree d) ∧
      orderedAbsoluteIntegral tree d (integrand scale) < ⊤ ∧
      ‖orderedIntegral tree d (integrand scale)‖ ≤
        ∫ input : H, ‖integrand scale input‖ ∂sourceMeasure tree d) ∧
    Tendsto (fun scale : ℝ => orderedIntegral tree d (integrand scale))
      atTop (𝓝 (∫ originalState, Q originalState
        ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
          schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => orderedIntegral tree d (integrand scale))
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)
          ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
            nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro H state scaledVectors scaledRadial integrand
  let coefficient := definition73AssociatedEpsilonFactor d data.incidence epsilon
  have nonnegative : 0 ≤ coefficient := (zpow_pos hepsilon _).le
  let baseIntegrand := fun (scale : ℝ) (input : H) =>
    (terminalOutputProduct tree d presentations epsilon (scaledVectors scale) (scaledRadial scale)
      input.1.2 (starReader tree d input.1.1, input.2)).toReal * Q (state input)
  obtain ⟨originalL1, regularLimit, nonfullLimit⟩ :=
    integrable_and_tendsto_terminalOutput_regularSource tree schedule presentations
      hd hepsilon Q hQ hcompact vectorProfiles radialProfiles
      vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass
  have integrand_eq (scale : ℝ) :
      integrand scale = fun input => coefficient * baseIntegrand scale input := by
    funext input
    change (normalizedTerminalOutputProduct tree d presentations epsilon
      (scaledVectors scale) (scaledRadial scale)
        input.1.2 (starReader tree d input.1.1, input.2)).toReal * Q (state input) =
      coefficient * baseIntegrand scale input
    rw [normalizedTerminalOutputProduct_eq_scalar tree d presentations hepsilon,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal nonnegative]
    exact mul_assoc _ _ _
  have normalizedL1 (scale : ℝ) (positive : 0 < scale) :
      Integrable (integrand scale) (sourceMeasure tree d) := by
    rw [integrand_eq]
    exact (originalL1 scale positive).const_mul coefficient
  have ordered_eq (scale : ℝ) (positive : 0 < scale) :
      orderedIntegral tree d (integrand scale) =
        coefficient * ∫ input : H, baseIntegrand scale input ∂sourceMeasure tree d := by
    rw [orderedIntegral_eq_original tree d (normalizedL1 scale positive), integrand_eq]
    exact integral_const_mul coefficient _
  have eventuallyEqual :
      (fun scale : ℝ => orderedIntegral tree d (integrand scale)) =ᶠ[atTop]
      (fun scale : ℝ => coefficient *
        ∫ input : H, baseIntegrand scale input ∂sourceMeasure tree d) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
    exact ordered_eq scale positive
  refine ⟨?_, ?_, ?_⟩
  · intro scale positive
    refine ⟨normalizedL1 scale positive,
      orderedAbsoluteIntegral_lt_top tree d (normalizedL1 scale positive), ?_⟩
    rw [orderedIntegral_eq_original tree d (normalizedL1 scale positive)]
    exact norm_integral_le_integral_norm (integrand scale)
  · apply (tendsto_congr' eventuallyEqual).mpr
    simpa only [integral_smul_measure, smul_eq_mul, coefficient,
      sourceMeasure, baseIntegrand, H, state, scaledVectors, scaledRadial,
      ENNReal.toReal_ofReal (show 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon
        from nonnegative)] using regularLimit.const_mul coefficient
  · apply (tendsto_congr' eventuallyEqual).mpr
    simpa only [integral_smul_measure, smul_eq_mul, coefficient,
      sourceMeasure, baseIntegrand, H, state, scaledVectors, scaledRadial,
      ENNReal.toReal_ofReal (show 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon
        from nonnegative)] using nonfullLimit.const_mul coefficient

end

end Boltzmann.Molecule.ActualTerminalNormalizedProfile
