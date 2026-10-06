module

public import Boltzmann.Molecule.Definition93ActualCrossBottomIncidenceFiber
public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomFixedReadback

/-!
# Original mixed-fixed readers on the actual native incidence fiber


Locked arXiv:2408.07818v3, P9.3(2), Case2, (9.38)--(9.40), printed81.
Compose the actual native fiber anchor recovery with the original terminal
raw-state decoder. Its ALL-fixed restriction is precisely the original
F.top0/G.bottom1 chart at the prescribed pair (z1,z7); the original two
signed clock values are unchanged. No new fixed flag, label, fullness,
alignment or measure premise is introduced. This is a pointwise reader,
not a conditional-measure or physical associated-integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomIncidenceFixedReadback

open FixedTopContactSurface SlotZeroOutputJoint OpposedCCCrossBottomResidual
open OpposedCCJointPairSource OpposedCCCrossBottomFixedReadback
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw

noncomputable section

set_option maxHeartbeats 800000 in
/-- The actual native incidence reconstruction lands at the prescribed
original mixed-fixed boundary, retaining both original signed clocks. -/
theorem terminalPairDecoder_incidence_fixed_readbacks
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
    (n0 omega0 : HardSphere.CollisionNormal d) {epsilon : ℝ} (he : 0 < epsilon)
    (z1 z7 : PhasePoint d) (timeF timeG : ℝ) (clockDifferent : timeF ≠ timeG)
    (hz : epsilon < ‖z7.1 - z1.1 + timeF • (z7.2 - z1.2)‖)
    (theta : Metric.sphere
      (0 : (Submodule.span ℝ {(outputNormal n0 0
        (z7.1 - z1.1 + timeF • (z7.2 - z1.2)) : Velocity d)})ᗮ) 1)
    (alpha : ℝ) :
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
    let eta := heightChart (outputNormal n0 0 zeta) (epsilon / ‖zeta‖) theta
    let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
    let v6 := z7.2 + alpha • (eta : Velocity d) + sigma
    let jointG := forwardJoint epsilon z7 timeG eta v6
    let shared := jointG.2.2.1
    ∀ w : (Submodule.span ℝ {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
      let jointF := outputJoint epsilon z1 timeF
        (outputNormal omega0 z1.2 shared.2) (shared.2 + (w : Velocity d)) shared.2
      let state := terminalPairDecoder data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
      definition73RestrictFixedPhase d data.incidence state.1 = chart.symm (z1, z7) ∧
        state.2 F = timeF ∧ state.2 G = timeG := by
  let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
  let eta := heightChart (outputNormal n0 0 zeta) (epsilon / ‖zeta‖) theta
  let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
  let v6 := z7.2 + alpha • (eta : Velocity d) + sigma
  let jointG := forwardJoint epsilon z7 timeG eta v6
  let shared := jointG.2.2.1
  let anchor : PhasePoint d := (shared.1 + timeF • (shared.2 - z1.2), z1.2)
  have anchorRead : anchor = z1 :=
    (ActualCrossBottomIncidenceFiber.forwardJoint_prescribed_anchor_readbacks
      n0 he z1 z7 timeF timeG clockDifferent hz theta alpha).2.2.2
  dsimp only
  intro w
  have fixed := (terminalPairDecoder_restrictFixed_eq_cross_bottom data wellFormed F G
    different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule epsilon timeF timeG z7 z1.2 v6 eta omega0 w).2
  have reads := terminalPairDecoder_cross_bottom_readbacks data wellFormed F G
    different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    noEmpty schedule epsilon timeF timeG z7 z1.2 v6 eta omega0 w
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let stateAt : PhasePoint d → Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    fun first => terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule
      (outputJoint epsilon first timeF (outputNormal omega0 z1.2 shared.2)
        (shared.2 + (w : Velocity d)) shared.2, jointG)
  have combined :
      definition73RestrictFixedPhase d data.incidence (stateAt anchor).1 =
        chart.symm (anchor, z7) ∧
      (stateAt anchor).2 F = timeF ∧ (stateAt anchor).2 G = timeG :=
    ⟨fixed, reads.2.2⟩
  rw [anchorRead] at combined
  exact combined

end

end Boltzmann.Molecule.OriginalCrossBottomIncidenceFixedReadback
