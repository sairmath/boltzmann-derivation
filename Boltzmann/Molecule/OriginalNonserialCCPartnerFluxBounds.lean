module

public import Boltzmann.Molecule.Definition93OpposedCCJointPairSource
public import Boltzmann.Molecule.NativePositionResidualReadback
public import Boltzmann.HardSphere.PerpendicularOutputReadback

/-!
# Original Case 3 speed support bounds both partner flux coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
the original all-edge velocity cutoff and Case 3, (9.41)--(9.45).
The literal bond remains F.bottom1 = G.top0. Both native reference
spheres produce the actual frame normals used in the two complete
dependent output joints. Reflection transports the perpendicular
condition, and the total output-normal displacement identity gives
orthogonality to each relative velocity, including zero displacement.

The SAME original decoded state reads both original top pairs. Their
normal velocity differences are exactly the two scalar flux parameters,
so the original all-edge speed cutoff bounds their absolute values by
2R. The second anchor is the actual first bottom-second phase. Neither
the normals, scalar parameters, original signed clocks nor fixed flags
are replaced. No clock gap, positive radius, measurable Q, supplied
orthogonality, contact, source, AE or fixed-fiber law is assumed. The
coordinate argument is independent of the particular fixed-end shape.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCPartnerFluxBounds

open HardSphere MeasurableNormalReflection ActualOutputNormal
open FixedTopContactSurface SlotZeroOutputJoint OpposedCCJointPairSource
open IncomingOMixedRawReadback NativePositionResidualReadback
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem inner_displacement_frameNormal_eq_zero
    {d : ℕ} (n0 nref : CollisionNormal d) (u : Velocity d)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) 1) :
    inner ℝ u (frameNormal n0 nref u theta : Velocity d) = 0 := by
  let target := outputNormal n0 0 u
  have mapped : normalReflection nref target
      ((theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) : Velocity d) ∈
      (Submodule.span ℝ {(target : Velocity d)})ᗮ :=
    (normalReflection_mem_perpendicular_iff nref target _).mpr
      (theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ).property
  have orthogonal : inner ℝ (target : Velocity d)
      (frameNormal n0 nref u theta : Velocity d) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp mapped
  have displacement : ‖u‖ • (target : Velocity d) = u := by
    simpa only [sub_zero] using
      PerpendicularOutputReadback.norm_sub_smul_outputNormal n0 (0 : Velocity d) u
  calc
    inner ℝ u (frameNormal n0 nref u theta : Velocity d) =
        inner ℝ (‖u‖ • (target : Velocity d))
          (frameNormal n0 nref u theta : Velocity d) :=
      congrArg (fun v : Velocity d =>
        inner ℝ v (frameNormal n0 nref u theta : Velocity d)) displacement.symm
    _ = 0 := by rw [real_inner_smul_left, orthogonal, mul_zero]

private theorem abs_normal_coordinate_le_two_mul
    {d : ℕ} (anchor u : Velocity d) (omega : CollisionNormal d) (a R : ℝ)
    (orthogonal : inner ℝ u (omega : Velocity d) = 0)
    (anchorSpeed : ‖anchor‖ ≤ R)
    (partnerSpeed : ‖anchor + a • (omega : Velocity d) + u‖ ≤ R) :
    |a| ≤ 2 * R := by
  have coefficient : inner ℝ
      ((anchor + a • (omega : Velocity d) + u) - anchor)
      (omega : Velocity d) = a := by
    rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, CollisionNormal.norm_coe, one_pow, mul_one, orthogonal]
    ring
  calc
    |a| = |inner ℝ ((anchor + a • (omega : Velocity d) + u) - anchor)
        (omega : Velocity d)| := (congrArg abs coefficient).symm
    _ ≤ ‖(anchor + a • (omega : Velocity d) + u) - anchor‖ *
        ‖(omega : Velocity d)‖ := abs_real_inner_le_norm _ _
    _ = ‖(anchor + a • (omega : Velocity d) + u) - anchor‖ := by
      rw [CollisionNormal.norm_coe, mul_one]
    _ ≤ ‖anchor + a • (omega : Velocity d) + u‖ + ‖anchor‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add partnerSpeed anchorSpeed
    _ = 2 * R := (two_mul R).symm

/-- Original all-edge speed support of the SAME decoded test bounds both
actual scalar fluxes. Native-sphere orthogonality is derived internally;
all real radii and signed clocks, including equal clocks, are allowed. -/
theorem original_speed_support_implies_partner_flux_bounds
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
    (noEmpty : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (R : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ originalState, Q originalState ≠ 0 →
      ∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R)
    (n0 refF refG : CollisionNormal d)
    (initial : PhasePoint d) (timeF timeG : ℝ)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
    (a b : ℝ) (uF uG : Velocity d) :
    let omegaF := frameNormal n0 refF uF thetaF
    let omegaG := frameNormal n0 refG uG thetaG
    let first := outputJoint epsilon initial timeF omegaF
      (initial.2 + a • (omegaF : Velocity d) + uF)
      (initial.2 + a • (omegaF : Velocity d))
    let second := outputJoint epsilon first.2.1.2 timeG omegaG
      (first.2.1.2.2 + b • (omegaG : Velocity d) + uG)
      (first.2.1.2.2 + b • (omegaG : Velocity d))
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (first, second)
    Q state ≠ 0 → |a| ≤ 2 * R ∧ |b| ≤ 2 * R := by
  let omegaF := frameNormal n0 refF uF thetaF
  let omegaG := frameNormal n0 refG uG thetaG
  let first := outputJoint epsilon initial timeF omegaF
    (initial.2 + a • (omegaF : Velocity d) + uF)
    (initial.2 + a • (omegaF : Velocity d))
  let second := outputJoint epsilon first.2.1.2 timeG omegaG
    (first.2.1.2.2 + b • (omegaG : Velocity d) + uG)
    (first.2.1.2.2 + b • (omegaG : Velocity d))
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (first, second)
  change Q state ≠ 0 → |a| ≤ 2 * R ∧ |b| ≤ 2 * R
  intro nonzero
  have supported := support state nonzero
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations 1 bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    (initial, (first.2.2.2, second.2.2.2)) first.2.1 second.2.1 timeF timeG
  simp only [definition73PhasePairAtSlot_one] at reads
  change (presentations F).incomingPhasePair state.1 = first.2.1 ∧
    (presentations F).outgoingPhasePair state.1 = first.2.2 ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = second.2.1 ∧
    (presentations G).outgoingPhasePair state.1 = second.2.2 ∧
    state.2 G = timeG at reads
  have anchorReadF := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.2.1
  change (state.1 ((presentations F).topEdgeAtSlot 0)).2 = initial.2 at anchorReadF
  have partnerReadF := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2)
    reads.2.1
  change (state.1 ((presentations F).topEdgeAtSlot 1)).2 =
    initial.2 + a • (omegaF : Velocity d) + uF at partnerReadF
  have anchorReadG := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.2.2.2.2.1
  change (state.1 ((presentations G).topEdgeAtSlot 0)).2 =
    first.2.1.2.2 at anchorReadG
  have partnerReadG := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2)
    reads.2.2.2.2.1
  change (state.1 ((presentations G).topEdgeAtSlot 1)).2 =
    first.2.1.2.2 + b • (omegaG : Velocity d) + uG at partnerReadG
  have anchorSpeedF : ‖initial.2‖ ≤ R := by
    simpa only [anchorReadF] using supported ((presentations F).topEdgeAtSlot 0)
  have partnerSpeedF : ‖initial.2 + a • (omegaF : Velocity d) + uF‖ ≤ R := by
    simpa only [partnerReadF] using supported ((presentations F).topEdgeAtSlot 1)
  have anchorSpeedG : ‖first.2.1.2.2‖ ≤ R := by
    simpa only [anchorReadG] using supported ((presentations G).topEdgeAtSlot 0)
  have partnerSpeedG : ‖first.2.1.2.2 + b • (omegaG : Velocity d) + uG‖ ≤ R := by
    simpa only [partnerReadG] using supported ((presentations G).topEdgeAtSlot 1)
  have orthogonalF : inner ℝ uF (omegaF : Velocity d) = 0 :=
    inner_displacement_frameNormal_eq_zero n0 refF uF thetaF
  have orthogonalG : inner ℝ uG (omegaG : Velocity d) = 0 :=
    inner_displacement_frameNormal_eq_zero n0 refG uG thetaG
  exact ⟨abs_normal_coordinate_le_two_mul initial.2 uF omegaF a R
      orthogonalF anchorSpeedF partnerSpeedF,
    abs_normal_coordinate_le_two_mul first.2.1.2.2 uG omegaG b R
      orthogonalG anchorSpeedG partnerSpeedG⟩

end

end Boltzmann.Molecule.OriginalNonserialCCPartnerFluxBounds
