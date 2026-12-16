module

public import Boltzmann.Molecule.Definition73SerialOutputNativeBoundary
public import Boltzmann.Molecule.Definition93OpposedCCJointSurface

/-!
# Original opposed C/C joint source in actual native boundary coordinates



Locked arXiv:2408.07818v3, P9.3(2), Case1, printed79--80, (9.30)--(9.34).
The original scheduled regular joint measure is transformed into the
original first anchor, two signed clocks and actual second bottom phase.
Both native perpendicular variables remain, with the original complete
raw test and actual terminal decoder. The original common velocity is
recovered from that boundary phase and the two original clocks.

The absolute time-gap Jacobian, both real inverse velocity powers and
both unnormalized radius factors are explicit. All source identities,
measurability and nonnegative integral exchanges are proved. The clock
diagonal is removed only under original native time volume. This whole
joint law is not an identity at every prescribed boundary, an unrestricted
physical Delta interpretation, or the full Proposition 9.3 estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCJointNativeBoundary

open MeasureTheory FixedTopContactSurface OpposedCCJointPairSource
open SlotZeroOutputJoint SerialOutputBoundaryChart HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Whole original source in literal native bottom-boundary coordinates,
retaining the SAME complete raw-state test and every original label. -/
theorem lintegral_joint_eq_native_boundary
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
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ state, T state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ anchor : PhasePoint d,
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
          (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
            ∫⁻ xG : Position d,
              let yF := recoverFirstOutput timeF timeG anchor yG xG
              ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
                ENNReal.ofReal (‖yG - yF‖ ^ (-((d : ℝ) - 2))) *
                  ∫⁻ wF : (Submodule.span ℝ
                      {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
                    let jointF := outputJoint epsilon anchor timeF
                      (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
                    ∫⁻ wG : (Submodule.span ℝ
                        {(outputNormal omega0 yF yG : Velocity d)})ᗮ,
                      T (terminalPairDecoder data wellFormed F G different exhaustive
                        presentations bond bondForm uniqueBond secondBond noEmpty schedule
                        (jointF, outputJoint epsilon jointF.2.1.1 timeG
                          (outputNormal omega0 yF yG) (yG + (wG : Velocity d)) yG)) := by
  have hd0 : 0 < d := by omega
  rw [OpposedCCJointSurface.lintegral_joint_eq_two_surfaces data wellFormed F G
    different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    noEmpty schedule hCF hCG hd0 he hT]
  apply lintegral_congr
  intro anchor
  have tested : Measurable (fun joints : ContactJoint d × ContactJoint d =>
      T (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule joints)) :=
    hT.comp (measurable_terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule)
  exact SerialOutputNativeBoundary.lintegral_two_surfaces_eq_native_boundary
    hd he anchor omega0 tested

end

end Boltzmann.Molecule.OpposedCCJointNativeBoundary
