module

public import Boltzmann.Molecule.Definition73CollisionOutgoingNonsingularity

/-!
# Actual strict C-contact sends outer-null input sets to outer-null output sets

Locked source: arXiv:2408.07818v3, Remark 3.24(1), Proposition 4.5(4),
and Appendix A, equations (A.1)--(A.2), printed pages 33, 35 and 187.
The local geometry is exactly the actual C update in equations (1.14)
and (7.3), not a collision with a separately frozen normal or time.

Velocity time reversal converts an actual outgoing virtual phase pair at
time `t` into an actual strict incoming pair at time `-t`. The SAME serial
collision update then returns the reversed original input. The proved
ordinary-volume outgoing marginal bound for the genuine regular-contact
kernel controls this reverse event. A measurable null envelope is used
only in the proof; the input null set and its full relational output image
are arbitrary sets. All actual real contact times are quantified together,
with no measurable selector or countable union over times.

This is a genuine one-contact forward-null theorem. It does not construct
a finite collision-word decomposition of a selected prescribed flow, prove
that flow's integral law, or cover unrecorded collision accumulation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Reverse both velocities while retaining both original virtual positions
and the original ordered particle pair. -/
def definition73PhasePairTimeReversal {d : ℕ}
    (z : PhasePoint d × PhasePoint d) : PhasePoint d × PhasePoint d :=
  ((z.1.1, -z.1.2), (z.2.1, -z.2.2))

/-- The literal velocity reversal is an involution on the original phase pair. -/
@[simp]
theorem definition73PhasePairTimeReversal_involutive {d : ℕ}
    (z : PhasePoint d × PhasePoint d) :
    definition73PhasePairTimeReversal (definition73PhasePairTimeReversal z) = z := by
  simp [definition73PhasePairTimeReversal]

/-- Time reversal preserves the original product Lebesgue measure. This is
ordinary velocity negation, not a state-dependent scattering assertion. -/
theorem measurePreserving_definition73PhasePairTimeReversal {d : ℕ} :
    MeasurePreserving (definition73PhasePairTimeReversal (d := d)) := by
  have phase : MeasurePreserving (fun z : PhasePoint d => (z.1, -z.2)) := by
    have source :=
      (MeasurePreserving.id (volume : Measure (Position d))).prod
        (Measure.measurePreserving_neg (volume : Measure (Velocity d)))
    exact source.congr (by fun_prop) (Filter.Eventually.of_forall fun z => rfl)
  exact (phase.prod phase).congr
    (by unfold definition73PhasePairTimeReversal; fun_prop)
    (Filter.Eventually.of_forall fun z => rfl)

private theorem collision_postVelocity_neg_both {d : ℕ}
    (v₁ v₂ normal : Velocity d) :
    HardSphere.postVelocity (-v₁) (-v₂) normal =
      -HardSphere.postVelocity v₁ v₂ normal := by
  have difference : -v₁ - -v₂ = -(v₁ - v₂) := by abel
  simp only [HardSphere.postVelocity, HardSphere.collisionCoefficient,
    difference, inner_neg_left, neg_smul]
  abel

private theorem collision_postPartnerVelocity_neg_both {d : ℕ}
    (v₁ v₂ normal : Velocity d) :
    HardSphere.postPartnerVelocity (-v₁) (-v₂) normal =
      -HardSphere.postPartnerVelocity v₁ v₂ normal := by
  have difference : -v₁ - -v₂ = -(v₁ - v₂) := by abel
  simp only [HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient,
    difference, inner_neg_left, neg_smul]
  abel

private theorem collision_timeReversal_separation {d : ℕ}
    (epsilon t : ℝ) (z : PhasePoint d × PhasePoint d) :
    let q := definition73PhasePairTimeReversal
      (definition73SerialOutput .C epsilon (t, z))
    q.1.1 - q.2.1 + (-t) • (q.1.2 - q.2.2) =
      z.1.1 - z.2.1 + t • (z.1.2 - z.2.2) := by
  dsimp only [definition73PhasePairTimeReversal, definition73SerialOutput]
  module

/-- Reverse a genuine strict incoming C-contact, including its actual time,
contact radius and SAME actual serial collision map. The reversed event
returns the original input with both velocities reversed. -/
theorem definition73SerialOutput_collision_timeReversal
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z : PhasePoint d × PhasePoint d) {t : ℝ}
    (hincoming : t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hcontact : ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon) :
    let q := definition73PhasePairTimeReversal
      (definition73SerialOutput .C epsilon (t, z));
    -t ∈ definition73IncomingTimes (q.1.1 - q.2.1) (q.1.2 - q.2.2) ∧
      ‖q.1.1 - q.2.1 + (-t) • (q.1.2 - q.2.2)‖ = epsilon ∧
      definition73SerialOutput .C epsilon (-t, q) =
        definition73PhasePairTimeReversal z := by
  let q := definition73PhasePairTimeReversal
    (definition73SerialOutput .C epsilon (t, z))
  let normal := definition73ContactNormal epsilon (t, z)
  have separation : q.1.1 - q.2.1 + (-t) • (q.1.2 - q.2.2) =
      z.1.1 - z.2.1 + t • (z.1.2 - z.2.2) :=
    collision_timeReversal_separation epsilon t z
  have unit : ‖normal‖ = 1 := norm_definition73ContactNormal he (t, z) hcontact
  have radial : z.1.1 - z.2.1 + t • (z.1.2 - z.2.2) = epsilon • normal := by
    dsimp only [normal, definition73ContactNormal]
    rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  have reverseNormal : definition73ContactNormal epsilon (-t, q) = normal := by
    change epsilon⁻¹ • (q.1.1 - q.2.1 + (-t) • (q.1.2 - q.2.2)) = normal
    rw [separation]
    rfl
  have coefficient : HardSphere.collisionCoefficient q.1.2 q.2.2 normal =
      HardSphere.collisionCoefficient z.1.2 z.2.2 normal := by
    change ⟪-HardSphere.postVelocity z.1.2 z.2.2 normal -
      -HardSphere.postPartnerVelocity z.1.2 z.2.2 normal, normal⟫_ℝ = _
    rw [show -HardSphere.postVelocity z.1.2 z.2.2 normal -
      -HardSphere.postPartnerVelocity z.1.2 z.2.2 normal =
        -(HardSphere.postVelocity z.1.2 z.2.2 normal -
          HardSphere.postPartnerVelocity z.1.2 z.2.2 normal) by abel,
      inner_neg_left]
    change -HardSphere.collisionCoefficient
      (HardSphere.postVelocity z.1.2 z.2.2 normal)
      (HardSphere.postPartnerVelocity z.1.2 z.2.2 normal) normal = _
    rw [HardSphere.collisionCoefficient_post _ _ _ unit, neg_neg]
  have reverseIncoming : -t ∈ definition73IncomingTimes
      (q.1.1 - q.2.1) (q.1.2 - q.2.2) := by
    change ⟪q.1.2 - q.2.2, q.1.1 - q.2.1 + (-t) • (q.1.2 - q.2.2)⟫_ℝ < 0
    rw [separation, radial, inner_smul_right]
    change epsilon * HardSphere.collisionCoefficient q.1.2 q.2.2 normal < 0
    rw [coefficient]
    change ⟪z.1.2 - z.2.2, z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)⟫_ℝ < 0
      at hincoming
    rw [radial, inner_smul_right] at hincoming
    exact hincoming
  have firstVelocity : HardSphere.postVelocity q.1.2 q.2.2
      (definition73ContactNormal epsilon (-t, q)) = -z.1.2 := by
    rw [reverseNormal]
    change HardSphere.postVelocity (-HardSphere.postVelocity z.1.2 z.2.2 normal)
      (-HardSphere.postPartnerVelocity z.1.2 z.2.2 normal) normal = _
    rw [collision_postVelocity_neg_both, HardSphere.postVelocity_twice _ _ _ unit]
  have secondVelocity : HardSphere.postPartnerVelocity q.1.2 q.2.2
      (definition73ContactNormal epsilon (-t, q)) = -z.2.2 := by
    rw [reverseNormal]
    change HardSphere.postPartnerVelocity (-HardSphere.postVelocity z.1.2 z.2.2 normal)
      (-HardSphere.postPartnerVelocity z.1.2 z.2.2 normal) normal = _
    rw [collision_postPartnerVelocity_neg_both,
      HardSphere.postPartnerVelocity_twice _ _ _ unit]
  have reverseContact : ‖q.1.1 - q.2.1 + (-t) • (q.1.2 - q.2.2)‖ = epsilon := by
    simpa only [separation] using hcontact
  refine ⟨reverseIncoming, reverseContact, ?_⟩
  change ((q.1.1 + (-t) • (q.1.2 - HardSphere.postVelocity q.1.2 q.2.2
      (definition73ContactNormal epsilon (-t, q))),
      HardSphere.postVelocity q.1.2 q.2.2
        (definition73ContactNormal epsilon (-t, q))),
    (q.2.1 + (-t) • (q.2.2 - HardSphere.postPartnerVelocity q.1.2 q.2.2
      (definition73ContactNormal epsilon (-t, q))),
      HardSphere.postPartnerVelocity q.1.2 q.2.2
        (definition73ContactNormal epsilon (-t, q)))) = _
  rw [firstVelocity, secondVelocity]
  apply Prod.ext
  · apply Prod.ext
    · dsimp only [q, definition73PhasePairTimeReversal, definition73SerialOutput]
      module
    · rfl
  · apply Prod.ext
    · dsimp only [q, definition73PhasePairTimeReversal, definition73SerialOutput]
      module
    · rfl

/-- The complete relational image of an arbitrary outer-null phase-pair set
under all genuine strict incoming C-contacts is outer-null. Both contact time
and normal depend on the input; no measurable choice of either is assumed. -/
theorem volume_definition73ActualCollision_forwardImage_eq_zero
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (exceptional : Set (PhasePoint d × PhasePoint d))
    (hexceptional : volume exceptional = 0) :
    volume {q : PhasePoint d × PhasePoint d |
      ∃ z ∈ exceptional, ∃ t : ℝ,
        t ∈ definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2) ∧
        ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon ∧
        q = definition73SerialOutput .C epsilon (t, z)} = 0 := by
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  let reverse := definition73PhasePairTimeReversal (d := d)
  have reversePreserving : MeasurePreserving reverse :=
    measurePreserving_definition73PhasePairTimeReversal
  let envelope := toMeasurable volume (reverse ⁻¹' exceptional)
  have envelopeMeasurable : MeasurableSet envelope := measurableSet_toMeasurable _ _
  have envelopeNull : volume envelope = 0 := by
    rw [measure_toMeasurable]
    exact reversePreserving.quasiMeasurePreserving.preimage_null hexceptional
  let G : PhasePoint d × PhasePoint d → ℝ≥0∞ := envelope.indicator 1
  have measurableG : Measurable G := measurable_const.indicator envelopeMeasurable
  let mass := fun z : PhasePoint d × PhasePoint d =>
    ∫⁻ output, G output.2 ∂definition73RegularContactKernel d .C (epsilon, z)
  have measurableMass : Measurable mass :=
    ((measurableG.comp measurable_snd).lintegral_kernel
      (κ := definition73RegularContactKernel d .C)).comp
        (measurable_const.prodMk measurable_id)
  have integratedNull : (∫⁻ z, mass z) = 0 := by
    apply le_antisymm _ bot_le
    calc
      (∫⁻ z, mass z) ≤ ∫⁻ z, G z :=
        lintegral_definition73CollisionRegularContactKernel_outgoing_le hd he measurableG
      _ = volume envelope := lintegral_indicator_one envelopeMeasurable
      _ = 0 := envelopeNull
  have massZero : mass =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff measurableMass).mp integratedNull
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [reversePreserving.quasiMeasurePreserving.ae massZero] with q hq
  rintro ⟨z, hz, t, hincoming, hcontact, rfl⟩
  obtain ⟨reverseIncoming, reverseContact, reverseOutput⟩ :=
    definition73SerialOutput_collision_timeReversal he z hincoming hcontact
  have inEnvelope : reverse z ∈ envelope :=
    subset_toMeasurable volume (reverse ⁻¹' exceptional) (by
      change definition73PhasePairTimeReversal (definition73PhasePairTimeReversal z) ∈
        exceptional
      simpa only [definition73PhasePairTimeReversal_involutive] using hz)
  have exactMass : mass (reverse (definition73SerialOutput .C epsilon (t, z))) = 1 := by
    dsimp only [mass, reverse]
    rw [definition73RegularContactKernel_eq_dirac .C _ reverseIncoming reverseContact,
      lintegral_dirac, reverseOutput]
    exact Set.indicator_of_mem inEnvelope 1
  exact one_ne_zero (exactMass.symm.trans hq)

end

end Boltzmann.Molecule
