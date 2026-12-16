module

public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomJointAngular
public import Boltzmann.Molecule.Definition93IncomingOMixedNormalization

/-!
# The original cross-bottom C/C normalization in the actual whole source



Locked arXiv:2408.07818v3, P9.3(2) Case2, (9.35)--(9.37), printed80--81,
and Definition7.3(4). The original fixed labels are F.top0/G.bottom1.
The existing kind-independent literal incidence normalization applies
without retagging the original molecule or replacing G by an O atom.
It cancels exactly one of the two native surface factors in the proved
original scheduled-source identity. The SAME full raw-state test, actual
second C output, recovered first anchor and signed times are retained.

This is the normalized whole-source identity, not a prescribed mixed-fixed
trace or physical Delta law. Nonnegative tests and their integrals may
be infinite; the cancellation involves only finite positive radius factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCCrossBottomNormalizedSource

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCJointPairSource OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The original mixed-fixed incidence prefactor leaves exactly one
surface-radius factor in the actual complete cross-bottom source. -/
theorem normalized_lintegral_joint_eq_cross_bottom_angular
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
        edge = (presentations G).bottomEdgeAtSlot 1)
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
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, ∫⁻ z7 : PhasePoint d,
          ∫⁻ v6 : Velocity d, ∫⁻ timeG : ℝ,
            ∫⁻ eta : HardSphere.CollisionNormal d,
              let jointG := forwardJoint epsilon z7 timeG eta v6
              let shared := jointG.2.2.1
              let anchor : PhasePoint d :=
                (shared.1 + timeF • (shared.2 - velocity), velocity)
              ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
                (ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
                  ∫⁻ w : (Submodule.span ℝ
                      {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
                    T (terminalPairDecoder data wellFormed F G different exhaustive
                      presentations bond bondForm uniqueBond secondBond noEmpty schedule
                      (outputJoint epsilon anchor timeF
                        (outputNormal omega0 velocity shared.2)
                        (shared.2 + (w : Velocity d)) shared.2, jointG)))
              ∂HardSphere.collisionSphereMeasure d := by
  rw [OpposedCCCrossBottomJointAngular.lintegral_joint_eq_cross_bottom_angular
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond noEmpty schedule hCF hCG hd he omega0 hT]
  have normalization := IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    fixed_shape noEmpty epsilon
  have cancel : ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
      ENNReal.ofReal (epsilon ^ (d - 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg he.le _)),
      inv_mul_cancel₀ (pow_ne_zero _ he.ne'), ENNReal.ofReal_one]
  rw [normalization, pow_two, ← mul_assoc, ← mul_assoc, cancel, one_mul]

end

end Boltzmann.Molecule.OpposedCCCrossBottomNormalizedSource
