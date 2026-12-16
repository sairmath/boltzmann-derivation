module

public import Boltzmann.Molecule.ActualCollisionContactSelector

/-!
# The actual collision pair is strictly outgoing at its selected contact

Locked source: arXiv:2408.07818v3, equation (1.14), Definitions 3.7--3.8
and 7.3(2a), with Remark 7.4(1), printed pages 6, 27--28 and 64--65.
The SAME C serial output preserves the two contact positions at the actual
event time and reverses the radial relative-velocity scalar. Its contact
normal is normalized by the positive-radius equation, not supplied as an
independent fixed normal or phase-alignment premise.

On the genuine strict-contact domain, the existing selector supplies the
actual incoming sign and radius. The actual state-dependent collision map
therefore has strictly positive outgoing radial scalar at THAT selected
time. In particular the outgoing affine pair is not strictly incoming at
the lower endpoint corresponding to its own collision.

All times are literal real clocks, and the original virtual-phase carrier
is retained. The physical contact positions are preserved, whereas the
virtual position intercepts generally change. No positive dimension is
needed. This concerns only the active pair, not a third particle, another
pair, a whole frontier, or a selected physical trajectory. No separation,
outgoing-endpoint regularity of other pairs, or branch classification is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped InnerProductSpace

noncomputable section

/-- At an actual positive-radius contact, the SAME serial C map reverses
the exact affine radial scalar. Neither the incoming sign nor a separately
chosen unit normal is a premise of this algebraic identity. -/
theorem definition73SerialOutput_collision_contact_inner_eq_neg
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (phases : PhasePoint d × PhasePoint d) {time : ℝ}
    (radius : ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon) :
    let outgoing := definition73SerialOutput .C epsilon (time, phases)
    ⟪outgoing.1.2 - outgoing.2.2,
      outgoing.1.1 - outgoing.2.1 + time • (outgoing.1.2 - outgoing.2.2)⟫_ℝ =
      -⟪phases.1.2 - phases.2.2,
        phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)⟫_ℝ := by
  let outgoing := definition73SerialOutput .C epsilon (time, phases)
  let normal := definition73ContactNormal epsilon (time, phases)
  change ⟪outgoing.1.2 - outgoing.2.2,
      outgoing.1.1 - outgoing.2.1 + time • (outgoing.1.2 - outgoing.2.2)⟫_ℝ =
    -⟪phases.1.2 - phases.2.2,
      phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)⟫_ℝ
  have separation : outgoing.1.1 - outgoing.2.1 +
      time • (outgoing.1.2 - outgoing.2.2) =
      phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2) := by
    dsimp only [outgoing, definition73SerialOutput]
    module
  have unit : ‖normal‖ = 1 := norm_definition73ContactNormal he (time, phases) radius
  have radial : phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2) =
      epsilon • normal := by
    dsimp only [normal, definition73ContactNormal]
    rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  have coefficient : HardSphere.collisionCoefficient outgoing.1.2 outgoing.2.2 normal =
      -HardSphere.collisionCoefficient phases.1.2 phases.2.2 normal := by
    change HardSphere.collisionCoefficient
      (HardSphere.postVelocity phases.1.2 phases.2.2 normal)
      (HardSphere.postPartnerVelocity phases.1.2 phases.2.2 normal) normal = _
    exact HardSphere.collisionCoefficient_post phases.1.2 phases.2.2 normal unit
  calc
    ⟪outgoing.1.2 - outgoing.2.2,
        outgoing.1.1 - outgoing.2.1 + time • (outgoing.1.2 - outgoing.2.2)⟫_ℝ =
        epsilon * HardSphere.collisionCoefficient outgoing.1.2 outgoing.2.2 normal := by
      change ⟪outgoing.1.2 - outgoing.2.2,
          outgoing.1.1 - outgoing.2.1 + time • (outgoing.1.2 - outgoing.2.2)⟫_ℝ =
        epsilon * ⟪outgoing.1.2 - outgoing.2.2, normal⟫_ℝ
      rw [separation, radial, real_inner_smul_right]
    _ = epsilon * -HardSphere.collisionCoefficient phases.1.2 phases.2.2 normal :=
      congrArg (fun scalar : ℝ => epsilon * scalar) coefficient
    _ = -⟪phases.1.2 - phases.2.2,
        phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)⟫_ℝ := by
      rw [radial, real_inner_smul_right]
      change epsilon * -HardSphere.collisionCoefficient phases.1.2 phases.2.2 normal =
        -(epsilon * HardSphere.collisionCoefficient phases.1.2 phases.2.2 normal)
      ring

/-- The actual state-dependent pair map is strictly outgoing at its OWN
selected contact time. Both the time and the unit normal come from the
genuine input-domain contact, not an independent alignment hypothesis. -/
theorem definition73ActualCollisionMap_outgoing_inner_pos
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (phases : PhasePoint d × PhasePoint d)
    (member : phases ∈ definition73StrictIncomingContactDomain epsilon) :
    let time := definition73ActualCollisionContactTime epsilon phases
    let outgoing := definition73ActualCollisionMap epsilon phases
    0 < ⟪outgoing.1.2 - outgoing.2.2,
      outgoing.1.1 - outgoing.2.1 + time • (outgoing.1.2 - outgoing.2.2)⟫_ℝ := by
  let time := definition73ActualCollisionContactTime epsilon phases
  let outgoing := definition73ActualCollisionMap epsilon phases
  change 0 < ⟪outgoing.1.2 - outgoing.2.2,
    outgoing.1.1 - outgoing.2.1 + time • (outgoing.1.2 - outgoing.2.2)⟫_ℝ
  have contact := definition73ActualCollisionContactTime_spec epsilon (z := phases) member
  have reflected : ⟪outgoing.1.2 - outgoing.2.2,
      outgoing.1.1 - outgoing.2.1 + time • (outgoing.1.2 - outgoing.2.2)⟫_ℝ =
      -⟪phases.1.2 - phases.2.2,
        phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)⟫_ℝ :=
    definition73SerialOutput_collision_contact_inner_eq_neg he phases
      (time := time) contact.2
  rw [reflected]
  exact neg_pos.mpr contact.1

/-- At the original selected event time, the outgoing affine active pair
cannot be strictly incoming again. No assertion is made about other pairs
at that endpoint or about off-domain totalized collision outputs. -/
theorem definition73ActualCollisionMap_contactTime_not_mem_outgoingIncomingTimes
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (phases : PhasePoint d × PhasePoint d)
    (member : phases ∈ definition73StrictIncomingContactDomain epsilon) :
    let time := definition73ActualCollisionContactTime epsilon phases
    let outgoing := definition73ActualCollisionMap epsilon phases
    time ∉ definition73IncomingTimes
      (outgoing.1.1 - outgoing.2.1) (outgoing.1.2 - outgoing.2.2) := by
  let time := definition73ActualCollisionContactTime epsilon phases
  let outgoing := definition73ActualCollisionMap epsilon phases
  change ¬ (⟪outgoing.1.2 - outgoing.2.2,
    outgoing.1.1 - outgoing.2.1 + time • (outgoing.1.2 - outgoing.2.2)⟫_ℝ < 0)
  exact not_lt_of_ge (definition73ActualCollisionMap_outgoing_inner_pos he phases member).le

end

end Boltzmann.Molecule
