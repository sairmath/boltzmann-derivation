module

public import Boltzmann.Molecule.OriginalNonserialCCBranchBoundaryMajorant
public import Boltzmann.Molecule.NativeFreeUpsilonTerminalPositionGain

/-!
# The original raw-branch terminal marginal at every printed exponent


Locked Proposition9.3(2), printed78--82, (9.23),(9.43)--(9.45).
This propagates the free real exponent through the actual ORIGINAL
decoded raw test and its ALL-fixed boundary pairing. The already proved
pointwise raw-branch majorant supplies the two speed bounds and the
clock bound from the SAME original nonzero-Q support. The uniform
C1423 threshold precedes every upsilon and all original geometry/tests.

If the clock gap fails, the actual Q vanishes for every shared velocity;
no transformed-gap hypothesis is supplied. Otherwise the genuine native
weighted terminal-position estimate applies to the closed branch.
The disjoint raw sign indicator is retained, including its assignment
of zero to the false branch. Both scalar flux parameters remain in the
complete joints; no original variables are dropped from Q.

Neither Q nor the boundary test requires measurability or finiteness.
This is the actual shared-velocity integral step, not a whole-source,
window-integrated, prescribed physical-fiber or full P9.3 assertion.
The later outer scalar-flux, sphere, clock and endpoint integrations
remain separate. The Haar transport reused in C1423 is the existing proved
theorem; this file changes no existing source or proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeFreeUpsilonTerminalMarginal

open MeasureTheory Set HardSphere NativeTerminalPositionMap
open NativeTwoPartnerFixedFrameSource OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition
open OriginalNonserialCCBranchBoundaryMajorant
open scoped ENNReal

noncomputable section

/-- One dimension-only scale handles every printed exponent in the actual
original raw-branch shared-velocity integral. Original support supplies the
clock gap or forces the entire SAME-Q integrand to vanish. -/
theorem exists_positive_scale_branch_shared_integral_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)) →
      ∀ (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (_bound : ∀ originalState, Q originalState ≤ 1)
    (_support : ∀ originalState, Q originalState ≠ 0 →
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤
          ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
    (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
    (n0 : CollisionNormal d) (choice : Bool × Bool)
    (initial : PhasePoint d) (timeF timeG : ℝ) (terminalVelocity : Velocity d)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ
      {((if choice.1 then collisionNormalNeg n0 else n0 : CollisionNormal d) :
        Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ
      {((if choice.2 then collisionNormalNeg n0 else n0 : CollisionNormal d) :
        Velocity d)})ᗮ) 1)
    (a b : ℝ),
    let refF := if choice.1 then collisionNormalNeg n0 else n0
    let refG := if choice.2 then collisionNormalNeg n0 else n0
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let state := fun shared : Velocity d =>
      terminalPairDecoder data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty schedule
        (fixedFrameJoints epsilon n0 refF refG
          (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
            (thetaF, thetaG), (a, b)))
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      (∫⁻ shared : Velocity d,
        ENNReal.ofReal (‖shared - initial.2‖⁻¹) *
          ENNReal.ofReal (‖terminalVelocity - shared‖⁻¹) *
          (rawHemisphereBranch data F G presentations bond n0 choice).indicator
            (fun raw => Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1))
            (state shared) ∂(volume : Measure (Velocity d))) ≤
      2 * ENNReal.ofReal (epsilon ^ upsilon) *
        ∫⁻ x : Position d, H (chart.symm (initial, (x, terminalVelocity)))
          ∂(volume : Measure (Position d)) := by
  obtain ⟨epsilon0, positive, atMostOne, gain⟩ :=
    NativeFreeUpsilonTerminalPositionGain.exists_positive_scale_lintegral_weighted_terminalPositionMap_le d hd
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small upsilon hupsilon data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule
    Q bound support H n0 choice initial timeF timeG terminalVelocity thetaF thetaG a b
  classical
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let state := fun shared : Velocity d =>
    terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule
      (fixedFrameJoints epsilon n0 refF refG
        (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
          (thetaF, thetaG), (a, b)))
  let branch := rawHemisphereBranch data F G presentations bond n0 choice
  let rawTest := fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1)
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let gamma := epsilon ^ upsilon
  let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧
    gamma ≤ ‖terminalVelocity - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
  let weight := fun v : Velocity d => ENNReal.ofReal (‖v - initial.2‖⁻¹) *
    ENNReal.ofReal (‖terminalVelocity - v‖⁻¹)
  let positionTest := fun x : Position d => H (chart.symm (initial, (x, terminalVelocity)))
  let phi := terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
    ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
    ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  have major (v : Velocity d) :
      (Q (state v) ≠ 0 → gamma ≤ |timeG - timeF|) ∧
      branch.indicator rawTest (state v) ≤ s.indicator (fun w => positionTest (phi w)) v :=
    decoded_branch_boundary_test_le_closed_branch data wellFormed F G different
      exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
      noEmpty schedule he upsilon Q bound support H n0 choice
      initial timeF timeG v terminalVelocity thetaF thetaG a b
  change c * (∫⁻ v : Velocity d, weight v * branch.indicator rawTest (state v)
    ∂(volume : Measure (Velocity d))) ≤
      2 * ENNReal.ofReal gamma * ∫⁻ x : Position d, positionTest x
  by_cases gap : gamma ≤ |timeG - timeF|
  · have firstSpeed : IsClosed {v : Velocity d | gamma ≤ ‖v - initial.2‖} :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have lastSpeed : IsClosed {v : Velocity d | gamma ≤ ‖terminalVelocity - v‖} :=
      isClosed_le continuous_const (continuous_const.sub continuous_id).norm
    have firstSign : IsClosed {v : Velocity d | inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0} :=
      isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
    have lastSign : IsClosed {v : Velocity d | inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0} :=
      isClosed_le (continuous_const.inner (continuous_const.sub continuous_id)) continuous_const
    have measurableBranch : MeasurableSet s :=
      (firstSpeed.inter (lastSpeed.inter (firstSign.inter lastSign))).measurableSet
    calc
      _ ≤ c * (∫⁻ v : Velocity d,
          weight v * s.indicator (fun w => positionTest (phi w)) v) :=
        mul_le_mul_right (lintegral_mono fun v => mul_le_mul_right (major v).2 (weight v)) c
      _ = c * (∫⁻ v : Velocity d,
          s.indicator (fun w => weight w * positionTest (phi w)) v) := by
        congr 1
        apply lintegral_congr
        intro v
        exact (Set.indicator_mul_right (i := v) s weight
          (fun w => positionTest (phi w))).symm
      _ = c * (∫⁻ v : Velocity d in s, weight v * positionTest (phi v)) := by
        rw [lintegral_indicator measurableBranch]
      _ ≤ _ := gain epsilon he small upsilon hupsilon n0 refF refG timeF timeG initial terminalVelocity
        thetaF thetaG gap positionTest
  · have rawZero (v : Velocity d) : branch.indicator rawTest (state v) = 0 := by
      have qzero : Q (state v) = 0 := by
        by_contra nonzero
        exact gap ((major v).1 nonzero)
      by_cases member : state v ∈ branch
      · rw [Set.indicator_of_mem member]
        exact mul_eq_zero_of_left qzero _
      · exact Set.indicator_of_notMem member rawTest
    simp only [rawZero, mul_zero, lintegral_zero]
    exact bot_le

end

end Boltzmann.Molecule.NativeFreeUpsilonTerminalMarginal
