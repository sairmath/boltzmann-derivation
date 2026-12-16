module

public import Boltzmann.Molecule.OriginalNonserialCCBoundaryTestReadback

/-!
# Exact original ALL-fixed reader in the native terminal-position chart


Locked arXiv:2408.07818v3, Definition 7.3/(7.6), printed64--65,
and Proposition9.3(2), Case3, printed81--82, (9.42)--(9.45).
The original raw decoder and fixed reader agree exactly with the native
terminal-position boundary chart, before support or integration. Both
original fixed labels and all scalar fluxes stay in the decoded state.

The proved pointwise comparison holds for EVERY boundary observable,
without a measurability premise. Testing with the indicator of the actual
decoded boundary singleton recovers exact equality. This uses universal
pointwise tests, not a termwise inference from an aggregate integral.
No arbitrary raw-test unit bound, gap, hemisphere, positive radius or
source/density law is assumed. This exact coordinate statement is not a
measure pushforward or physical prescribed-fiber assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCFixedFrameBoundaryReadback

open HardSphere FixedTopContactSurface OpposedCCJointPairSource
open NativeTwoPartnerFixedFrameSource NativeTerminalPositionMap
open scoped ENNReal

noncomputable section

/-- The complete original ALL-fixed reader is the literal native boundary
chart for every scalar-flux pair, including zero and degenerate inputs. -/
theorem restrictFixedPhase_decoded_eq_terminalPosition_chart
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (n0 refF refG : CollisionNormal d) (initial : PhasePoint d)
    (timeF timeG : ℝ) (shared terminalVelocity : Velocity d)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
    (a b : ℝ) :
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let joints := fixedFrameJoints epsilon n0 refF refG
      (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
        (thetaF, thetaG), (a, b))
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule joints
    definition73RestrictFixedPhase d data.incidence state.1 =
      chart.symm (initial,
        (terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
          ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
          ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) shared,
          terminalVelocity)) := by
  classical
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let joints := fixedFrameJoints epsilon n0 refF refG
    (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
      (thetaF, thetaG), (a, b))
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule joints
  let actual := definition73RestrictFixedPhase d data.incidence state.1
  let target := chart.symm (initial,
    (terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
      ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) shared,
      terminalVelocity))
  let H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞ :=
    fun fixed => if fixed = actual then 1 else 0
  have comparison :=
    OriginalNonserialCCBoundaryTestReadback.decoded_boundary_test_le_terminal_position_test
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon
      (fun _ => (1 : ℝ≥0∞)) (fun _ => le_rfl) H n0 refF refG initial timeF timeG
      shared terminalVelocity thetaF thetaG a b
  change 1 * H actual ≤ H target at comparison
  change actual = target
  by_contra differentBoundary
  have reversed : target ≠ actual := Ne.symm differentBoundary
  simp [H, reversed] at comparison

end

end Boltzmann.Molecule.OriginalNonserialCCFixedFrameBoundaryReadback
