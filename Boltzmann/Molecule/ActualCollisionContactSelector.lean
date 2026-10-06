module

public import Boltzmann.Molecule.ActualCollisionForwardNullImage
public import Boltzmann.Molecule.Definition73RadialTimeKernel

/-!
# A measurable actual strict-contact selector and collision branch

Locked source: arXiv:2408.07818v3, equation (1.14), Definitions 3.7--3.8,
Remark 3.24, equation (7.3), and Appendix A, printed pages 6, 27--28,
33, 64 and 187. The actual affine relative trajectory has at most one
STRICT incoming radius-epsilon contact. The existing measurable embedding
of its incoming time/radius graph supplies a measurable time selector by
`Function.extend`, exactly as in the existing radial-time kernel proof.

The domain is the literal existence of an actual strict contact. Its
measurability is derived from that embedding's actual range. The selector
equals EVERY genuine contact witness, not an assumed or independently
chosen time. Its zero extension off the domain makes no physical claim.
The collision map uses the unchanged `SerialOutput .C`, so both contact
time and normal depend on the original phase pair.

At positive diameter, collision followed by velocity reversal preserves
the actual strict-contact domain and is an involution there. This derives
injectivity of the actual collision branch. The collision map ALONE is not
asserted to be an involution, and no reversal invariance of its domain is
assumed. Times range over all real numbers. No fixed-normal approximation,
selected physical flow, branch-measure equality, or L1 law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

private def incomingRadiusMap (d : ℕ) :
    {p : (Velocity d × Velocity d) × ℝ //
      p.2 ∈ definition73IncomingTimes p.1.1 p.1.2} →
      (Velocity d × Velocity d) × ℝ :=
  fun p => (p.1.1, ‖p.1.1.1 + p.1.2 • p.1.1.2‖)

/-- The genuine strict incoming contact domain on the original ordered
phase pair, with unchanged real time and contact radius. -/
def definition73StrictIncomingContactDomain {d : ℕ} (epsilon : ℝ) :
    Set (PhasePoint d × PhasePoint d) :=
  {z | ∃ t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
    ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon}

/-- The literal existence domain is measurable because it is the preimage
of the existing incoming-radius graph embedding's measurable range. -/
theorem measurableSet_definition73StrictIncomingContactDomain
    {d : ℕ} (epsilon : ℝ) :
    MeasurableSet (definition73StrictIncomingContactDomain (d := d) epsilon) := by
  let parameters : PhasePoint d × PhasePoint d → (Velocity d × Velocity d) × ℝ :=
    fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), epsilon)
  have hphi : MeasurableEmbedding (incomingRadiusMap d) :=
    measurableEmbedding_definition73JointIncomingRadius d
  have domain_eq : definition73StrictIncomingContactDomain epsilon =
      parameters ⁻¹' Set.range (incomingRadiusMap d) := by
    ext z
    change (∃ t ∈ definition73IncomingTimes
        (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon) ↔
        ∃ p, incomingRadiusMap d p = parameters z
    constructor
    · rintro ⟨t, incoming, contact⟩
      exact ⟨⟨((z.1.1 - z.2.1, z.1.2 - z.2.2), t), incoming⟩,
        Prod.ext rfl contact⟩
    · rintro ⟨p, mapped⟩
      have positionEq : p.1.1.1 = z.1.1 - z.2.1 :=
        congrArg (fun q : (Velocity d × Velocity d) × ℝ => q.1.1) mapped
      have velocityEq : p.1.1.2 = z.1.2 - z.2.2 :=
        congrArg (fun q : (Velocity d × Velocity d) × ℝ => q.1.2) mapped
      have radiusEq : ‖p.1.1.1 + p.1.2 • p.1.1.2‖ = epsilon :=
        congrArg Prod.snd mapped
      refine ⟨p.1.2, ?_, ?_⟩
      · simpa only [positionEq, velocityEq] using p.2
      · simpa only [positionEq, velocityEq] using radiusEq
  rw [domain_eq]
  exact hphi.measurableSet_range.preimage (by dsimp only [parameters]; fun_prop)

/-- The unique actual strict contact time, obtained from the existing
incoming-radius graph and extended by zero where that graph has no preimage. -/
def definition73ActualCollisionContactTime {d : ℕ} (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) : ℝ :=
  Function.extend (incomingRadiusMap d) (fun p => p.1.2) (fun _ => 0)
    ((z.1.1 - z.2.1, z.1.2 - z.2.2), epsilon)

/-- Measurability of the actual time selector is derived from the graph
embedding; no measurable selection is supplied as a premise. -/
theorem measurable_definition73ActualCollisionContactTime
    {d : ℕ} (epsilon : ℝ) :
    Measurable (definition73ActualCollisionContactTime (d := d) epsilon) := by
  have hphi : MeasurableEmbedding (incomingRadiusMap d) :=
    measurableEmbedding_definition73JointIncomingRadius d
  have extended : Measurable
      (Function.extend (incomingRadiusMap d) (fun p => p.1.2) (fun _ => (0 : ℝ))) :=
    hphi.measurable_extend (by fun_prop) measurable_const
  exact extended.comp (by fun_prop)

/-- Every genuine strict-contact witness has exactly the selected time. -/
theorem definition73ActualCollisionContactTime_eq_of_contact
    {d : ℕ} (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) {t : ℝ}
    (incoming : t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (contact : ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon) :
    definition73ActualCollisionContactTime epsilon z = t := by
  let p : {p : (Velocity d × Velocity d) × ℝ //
      p.2 ∈ definition73IncomingTimes p.1.1 p.1.2} :=
    ⟨((z.1.1 - z.2.1, z.1.2 - z.2.2), t), incoming⟩
  have mapped : incomingRadiusMap d p =
      ((z.1.1 - z.2.1, z.1.2 - z.2.2), epsilon) := Prod.ext rfl contact
  have hphi : MeasurableEmbedding (incomingRadiusMap d) :=
    measurableEmbedding_definition73JointIncomingRadius d
  unfold definition73ActualCollisionContactTime
  rw [← mapped]
  exact hphi.injective.extend_apply _ _ p

/-- On the literal contact domain the selected time satisfies both original
strict-incoming and radius conditions. -/
theorem definition73ActualCollisionContactTime_spec
    {d : ℕ} (epsilon : ℝ) {z : PhasePoint d × PhasePoint d}
    (member : z ∈ definition73StrictIncomingContactDomain epsilon) :
    definition73ActualCollisionContactTime epsilon z ∈ definition73IncomingTimes
        (z.1.1 - z.2.1) (z.1.2 - z.2.2) ∧
      ‖z.1.1 - z.2.1 + definition73ActualCollisionContactTime epsilon z •
        (z.1.2 - z.2.2)‖ = epsilon := by
  obtain ⟨t, incoming, contact⟩ := member
  rw [definition73ActualCollisionContactTime_eq_of_contact epsilon z incoming contact]
  exact ⟨incoming, contact⟩

/-- The original C serial output at the genuine selected contact time.
The totalized value off the actual contact domain has no physical assertion. -/
def definition73ActualCollisionMap {d : ℕ} (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) : PhasePoint d × PhasePoint d :=
  definition73SerialOutput .C epsilon (definition73ActualCollisionContactTime epsilon z, z)

/-- The actual state-dependent collision map is measurable. -/
theorem measurable_definition73ActualCollisionMap {d : ℕ} (epsilon : ℝ) :
    Measurable (definition73ActualCollisionMap (d := d) epsilon) :=
  (continuous_definition73SerialOutput .C epsilon).measurable.comp
    ((measurable_definition73ActualCollisionContactTime epsilon).prodMk measurable_id)

/-- On every actual contact witness, the map is the SAME original serial
output, including the original time-dependent contact normal. -/
theorem definition73ActualCollisionMap_eq_serialOutput
    {d : ℕ} (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) {t : ℝ}
    (incoming : t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (contact : ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon) :
    definition73ActualCollisionMap epsilon z = definition73SerialOutput .C epsilon (t, z) := by
  unfold definition73ActualCollisionMap
  rw [definition73ActualCollisionContactTime_eq_of_contact epsilon z incoming contact]

/-- Actual collision followed by simultaneous reversal of both velocities. -/
def definition73TimeReversedActualCollisionMap {d : ℕ} (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) : PhasePoint d × PhasePoint d :=
  definition73PhasePairTimeReversal (definition73ActualCollisionMap epsilon z)

/-- The actual collision/reversal composition is measurable on the complete
original ordered phase-pair carrier. -/
theorem measurable_definition73TimeReversedActualCollisionMap
    {d : ℕ} (epsilon : ℝ) :
    Measurable (definition73TimeReversedActualCollisionMap (d := d) epsilon) :=
  (measurePreserving_definition73PhasePairTimeReversal (d := d)).measurable.comp
    (measurable_definition73ActualCollisionMap epsilon)

/-- Collision followed by reversal stays in the genuine strict-contact
domain, negates its actual contact time, and is an involution ON that domain. -/
theorem definition73TimeReversedActualCollisionMap_spec
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) {z : PhasePoint d × PhasePoint d}
    (member : z ∈ definition73StrictIncomingContactDomain epsilon) :
    definition73TimeReversedActualCollisionMap epsilon z ∈
        definition73StrictIncomingContactDomain epsilon ∧
      definition73ActualCollisionContactTime epsilon
          (definition73TimeReversedActualCollisionMap epsilon z) =
        -definition73ActualCollisionContactTime epsilon z ∧
      definition73TimeReversedActualCollisionMap epsilon
          (definition73TimeReversedActualCollisionMap epsilon z) = z := by
  obtain ⟨incoming, contact⟩ := definition73ActualCollisionContactTime_spec epsilon member
  have reversed := definition73SerialOutput_collision_timeReversal he z incoming contact
  have reverseTime := definition73ActualCollisionContactTime_eq_of_contact epsilon
    (definition73TimeReversedActualCollisionMap epsilon z) reversed.1 reversed.2.1
  have reverseOutput : definition73SerialOutput .C epsilon
      (-definition73ActualCollisionContactTime epsilon z,
        definition73TimeReversedActualCollisionMap epsilon z) =
      definition73PhasePairTimeReversal z := reversed.2.2
  refine ⟨⟨-definition73ActualCollisionContactTime epsilon z,
    reversed.1, reversed.2.1⟩, reverseTime, ?_⟩
  change definition73PhasePairTimeReversal
    (definition73SerialOutput .C epsilon
      (definition73ActualCollisionContactTime epsilon
        (definition73TimeReversedActualCollisionMap epsilon z),
        definition73TimeReversedActualCollisionMap epsilon z)) = z
  rw [reverseTime, reverseOutput, definition73PhasePairTimeReversal_involutive]

/-- The genuine actual C-contact branch is injective on its literal domain.
This follows from the derived reversed involution, not from a fixed normal. -/
theorem definition73ActualCollisionMap_injOn
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    Set.InjOn (definition73ActualCollisionMap (d := d) epsilon)
      (definition73StrictIncomingContactDomain epsilon) := by
  intro first firstMem second secondMem equal
  have reverseEqual : definition73TimeReversedActualCollisionMap epsilon first =
      definition73TimeReversedActualCollisionMap epsilon second :=
    congrArg definition73PhasePairTimeReversal equal
  calc
    first = definition73TimeReversedActualCollisionMap epsilon
        (definition73TimeReversedActualCollisionMap epsilon first) :=
      (definition73TimeReversedActualCollisionMap_spec he firstMem).2.2.symm
    _ = definition73TimeReversedActualCollisionMap epsilon
        (definition73TimeReversedActualCollisionMap epsilon second) :=
      congrArg (definition73TimeReversedActualCollisionMap epsilon) reverseEqual
    _ = second := (definition73TimeReversedActualCollisionMap_spec he secondMem).2.2

end

end Boltzmann.Molecule
