module

public import Boltzmann.Molecule.Definition93OpposedCCJointBoundaryPhase
public import Boltzmann.Molecule.Definition93OpposedCCNormalization

/-!
# Original normalized opposed C/C native boundary source



Locked arXiv:2408.07818v3, P9.3(2) Case1 (9.30)--(9.34), printed79--80.
The actual original F.top0/G.bottom0 incidence normalization cancels
exactly one of the two contact surface factors in the proved original
whole-joint source. The complete raw-state test, native boundary phases,
signed clocks, perpendicular volumes and real inverse weights remain.
Infinite nonnegative tests are allowed. This is a normalized whole-source
identity, not an every-fixed conditional law or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCNormalizedBoundarySource

open MeasureTheory FixedTopContactSurface OpposedCCJointPairSource
open SlotZeroOutputJoint SerialOutputBoundaryChart HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Original whole-joint test identity with both native boundary phases
outside the remaining actual parameters. No supplied density is assumed. -/
theorem normalized_lintegral_joint_eq_boundary_phase
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, T state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ anchor : PhasePoint d, ∫⁻ boundary : PhasePoint d,
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
          let yF := recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
          (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
            (ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
              ENNReal.ofReal (‖boundary.2 - yF‖ ^ (-((d : ℝ) - 2))) *
                ∫⁻ wF : (Submodule.span ℝ
                    {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
                  let jointF := outputJoint epsilon anchor timeF
                    (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
                  ∫⁻ wG : (Submodule.span ℝ
                      {(outputNormal omega0 yF boundary.2 : Velocity d)})ᗮ,
                    T (terminalPairDecoder data wellFormed F G different exhaustive
                      presentations bond bondForm uniqueBond secondBond noEmpty schedule
                      (jointF, outputJoint epsilon jointF.2.1.1 timeG
                        (outputNormal omega0 yF boundary.2)
                        (boundary.2 + (wG : Velocity d)) boundary.2))) := by
  rw [OpposedCCJointBoundaryPhase.lintegral_joint_eq_boundary_phase data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond
    secondBond noEmpty schedule hCF hCG hd he omega0 hT]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro anchor
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro boundary
  exact OpposedCCNormalization.associatedEpsilonFactor_mul_two_surface_factors
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    fixed_shape noEmpty he _

end

end Boltzmann.Molecule.OpposedCCNormalizedBoundarySource
