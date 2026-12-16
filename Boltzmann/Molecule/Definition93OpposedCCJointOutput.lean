module

public import Boltzmann.Molecule.Definition73SerialTwoContactOutput
public import Boltzmann.Molecule.Definition93OpposedCCJointSurface

/-!
# The original opposed C/C joint source in both output coordinates



Locked arXiv:2408.07818v3, P9.3(2), Case1, printed79--80,
(9.30)--(9.33). This starts with the actual original scheduled joint
measure, then applies both actual positive-flux substitutions to the SAME
complete original raw-state test. Both original signed clocks, all phase
positions and ordered pairs, and the dependent second anchor are retained.
Each native perpendicular fiber and real inverse velocity power appears
explicitly, as do both original radius factors. No measure/source or
output-alignment identity is supplied as an assumption.

This is the unconditioned whole joint law, not a law at every prescribed
mixed fixed boundary. Native boundary disintegration, normalization of the
associated integral and remaining time/profile exchanges are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCJointOutput

open MeasureTheory FixedTopContactSurface OpposedCCJointPairSource
open SlotZeroOutputJoint HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Actual original whole-state source identity with both output variables,
both intrinsic perpendicular integrals and the original complete decoder. -/
theorem lintegral_joint_eq_two_outputs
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
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ timeF : ℝ, ∫⁻ yF : Velocity d,
            ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
              ∫⁻ wF : (Submodule.span ℝ
                  {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
                let jointF := outputJoint epsilon anchor timeF
                  (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
                ENNReal.ofReal (epsilon ^ (d - 1)) *
                  ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
                    ENNReal.ofReal (‖yG - jointF.2.1.1.2‖ ^ (-((d : ℝ) - 2))) *
                      ∫⁻ wG : (Submodule.span ℝ
                          {(outputNormal omega0 jointF.2.1.1.2 yG : Velocity d)})ᗮ,
                        T (terminalPairDecoder data wellFormed F G different exhaustive
                          presentations bond bondForm uniqueBond secondBond noEmpty schedule
                          (jointF, outputJoint epsilon jointF.2.1.1 timeG
                            (outputNormal omega0 jointF.2.1.1.2 yG)
                            (yG + (wG : Velocity d)) yG)) := by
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
  exact SerialTwoContactOutput.lintegral_two_surfaces_eq_outputs
    hd he anchor omega0 tested

end

end Boltzmann.Molecule.OpposedCCJointOutput
