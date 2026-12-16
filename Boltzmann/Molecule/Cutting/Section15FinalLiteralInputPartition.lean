module

public import Boltzmann.Molecule.Cutting.Section15FinalNativePartition
public import Boltzmann.Molecule.Cutting.Section15FinalInputTimeOrder

/-!
# Actual finite cutting for the original literal equation-(7.8) input

Source: Proposition 15.1, equations (7.5)--(7.8), and Definitions 8.8--8.9.
The input below is exactly the existing literal input's real-time zero
extension: original star-edge carrier, printed minus spatial shift,
absolute density factors and exact initial-link factor. Measurability and
pointwise parent-time order are proved from that input, not supplied as
extra support hypotheses. No alternative error function is introduced.

The original parameter record supplies epsilon, Gamma, real Cstar, layer
width and the logarithmic-domain bound. The same prescribed reduction
supplies first-layer positivity, NoTwo and the canonical orientation.
The conclusion is the complete actual finite splitting/tree/count result.
Fullness, native connectedness and the same-E prefix realization remain
explicit source qualifications. This does not construct a top-layer
truncation-history realization, remove spectator roots, prove the printed
unrestricted Proposition 15.1, or invoke equation (3.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original literal Q has the complete actual finite family without
extra Q-measurability, support-order, NoTwo or orientation assumptions. -/
theorem section15FinalLiteralInputPartition
    {d N : ℕ} {trajectory : RawTrajectory d N} {terminal : ℝ≥0}
    (parameters : Proposition325Parameters)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data parameters.epsilon trajectory
      parameters.tau.1 terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate parameters.epsilon initial)
    (sameTrajectory : certificate.trajectory = trajectory)
    (input : SubintervalSubsystemBFKInput)
    (full : view.data.incidence.IsFull)
    (native : Subsingleton view.data.incidence.MoleculeComponent)
    (lineLabels : NormalizedLineLabeling view.data.incidence)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor
      (d := d) view.wellFormed lineLabels parameters.epsilon)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) <
      parameters.Gamma)
    (rankWindow : (parameters.Gamma : ℤ) < view.data.incidence.recollisionNumber
        view.wellFormed.bondOrientation Finset.univ ∧
      view.data.incidence.recollisionNumber view.wellFormed.bondOrientation Finset.univ ≤
        2 * (parameters.Gamma : ℤ)) :
    Section15NativeInputCutting view.data d parameters.epsilon full view.wellFormed.bondOrientation
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full
          (by rw [reduction.firstLayer_eq_one]) lineLabels parameters.tau fA initialLinks))
      parameters.Cstar := by
  have positive : 1 ≤ view.data.layers.bounds.ellLo := by rw [reduction.firstLayer_eq_one]
  have measurable := measurable_definition73RealTimeZeroExtension
    (measurable_definition73FullLiteralEquation78Input full positive
      lineLabels parameters.tau fA initialLinks)
  have ordered := section15FinalLiteralInput_ordered full positive
    lineLabels parameters.tau fA initialLinks
  have positiveCap : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  exact section15FinalNativeInputPartition view reduction labels certificate sameTrajectory
    input full native _ measurable ordered parameters.Gamma gammaLarge rankWindow
    parameters.Cstar (positiveCap.trans parameters.A_terminal_cast_le_log)
    parameters.Cstar_positive.le

end
end Boltzmann.HardSphere.Section15
