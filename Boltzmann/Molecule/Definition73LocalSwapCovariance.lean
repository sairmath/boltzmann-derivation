module

public import Boltzmann.Molecule.Definition73LocalPhaseTimeBridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: local simultaneous branch-swap covariance

This file records the exact covariance of the local
Definition 7.3 construction under one simultaneous relabeling: exchange the
two incoming (bottom) branches and exchange the two outgoing (top) branches.
The incoming relative position and velocity both change sign, so the contact
normal changes sign while the collision coefficient and its negative-part
flux remain unchanged.  The C- and O-atom serial outputs therefore exchange
their two output branches.

This operation is not a bottom--top reversal.  In particular, it neither
turns incoming phases into outgoing phases nor applies collision involutivity.
It is also distinct from `definition73LocalTimePhaseSwap`, which only changes
the representation order from `(time, phase pair)` to `(phase pair, time)`.
The final commuting square below makes that distinction explicit.

Everything here is local to one already ordered phase pair.  There is no atom
port choice, no global atom-coordinate choice-independence, no product over
atoms, and no assertion about `Delta_n`, `I_M`, equation (7.15), or any
Cutting/Section 8 API.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ## Three typed branch-swap representations -/

/-- Simultaneously exchange the two incoming branches while retaining the
literal event time.  The name records its input semantics; this is not a
bottom--top reversal. -/
def definition73LocalIncomingBranchSwap (d : ℕ) :
    (ℝ × (PhasePoint d × PhasePoint d)) ≃ᵐ
      (ℝ × (PhasePoint d × PhasePoint d)) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm

@[simp]
theorem definition73LocalIncomingBranchSwap_apply {d : ℕ}
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73LocalIncomingBranchSwap d p = (p.1, Prod.swap p.2) := rfl

/-- Exchange the two outgoing branches in the serial `(time, phase pair)`
carrier.  Although its underlying function agrees with the input swap, the
separate name prevents an input relabeling from being confused with its
covariant action on outputs. -/
def definition73LocalTimePhaseBranchSwap (d : ℕ) :
    (ℝ × (PhasePoint d × PhasePoint d)) ≃ᵐ
      (ℝ × (PhasePoint d × PhasePoint d)) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm

@[simp]
theorem definition73LocalTimePhaseBranchSwap_apply {d : ℕ}
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73LocalTimePhaseBranchSwap d p = (p.1, Prod.swap p.2) := rfl

/-- Exchange the two outgoing branches after the independent local carrier
reorder has placed the phase pair before the event time. -/
def definition73LocalPhaseTimeBranchSwap (d : ℕ) :
    ((PhasePoint d × PhasePoint d) × ℝ) ≃ᵐ
      ((PhasePoint d × PhasePoint d) × ℝ) :=
  MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ)

@[simp]
theorem definition73LocalPhaseTimeBranchSwap_apply {d : ℕ}
    (p : (PhasePoint d × PhasePoint d) × ℝ) :
    definition73LocalPhaseTimeBranchSwap d p = (Prod.swap p.1, p.2) := rfl

/-! ## Pointwise collision geometry -/

/-- Simultaneous exchange of both incoming branches negates the oriented
contact normal. -/
theorem definition73ContactNormal_branchSwap {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73ContactNormal epsilon (p.1, Prod.swap p.2) =
      -definition73ContactNormal epsilon p := by
  change epsilon⁻¹ •
      (p.2.2.1 - p.2.1.1 + p.1 • (p.2.2.2 - p.2.1.2)) =
    -(epsilon⁻¹ •
      (p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)))
  module

/-- The collision coefficient is invariant because both the velocity order
and the oriented normal are reversed.  Reversing only the normal would negate
this coefficient and is a different operation. -/
theorem definition73CollisionCoefficient_branchSwap {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    HardSphere.collisionCoefficient p.2.2.2 p.2.1.2
        (definition73ContactNormal epsilon (p.1, Prod.swap p.2)) =
      HardSphere.collisionCoefficient p.2.1.2 p.2.2.2
        (definition73ContactNormal epsilon p) := by
  rw [definition73ContactNormal_branchSwap,
    HardSphere.collisionCoefficient_swap_neg]

/-- The printed negative-part incoming flux is invariant under simultaneous
branch exchange. -/
theorem definition73IncomingFlux_branchSwap {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73IncomingFlux epsilon (p.1, Prod.swap p.2) =
      definition73IncomingFlux epsilon p := by
  change ENNReal.ofReal (-min
      (HardSphere.collisionCoefficient p.2.2.2 p.2.1.2
        (definition73ContactNormal epsilon (p.1, Prod.swap p.2))) 0) =
    ENNReal.ofReal (-min
      (HardSphere.collisionCoefficient p.2.1.2 p.2.2.2
        (definition73ContactNormal epsilon p)) 0)
  rw [definition73CollisionCoefficient_branchSwap]

/-- For either atom kind, exchanging both incoming branches exchanges both
outgoing branches.  In the C case this uses the genuine simultaneous
velocity/normal swap identities; in the O case it is literal. -/
theorem definition73SerialOutput_branchSwap {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73SerialOutput kind epsilon (p.1, Prod.swap p.2) =
      Prod.swap (definition73SerialOutput kind epsilon p) := by
  cases kind
  · simp only [definition73SerialOutput, Prod.swap]
    have hw : definition73ContactNormal epsilon (p.1, p.2.2, p.2.1) =
        -definition73ContactNormal epsilon p :=
      definition73ContactNormal_branchSwap epsilon p
    rw [hw,
      HardSphere.postVelocity_swap_neg,
      HardSphere.postPartnerVelocity_swap_neg]
  · rfl

/-! ## Vector and flux-vector fiber covariance -/

/-- The four vector-Dirac factors for swapped incoming branches are the
pushforward of the original fiber under the outgoing branch swap. -/
theorem definition73VectorDiracKernel_branchSwap {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73VectorDiracKernel kind epsilon (p.1, Prod.swap p.2) =
      (definition73VectorDiracKernel kind epsilon p).map
        (MeasurableEquiv.prodComm :
          (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d)) := by
  change Measure.dirac
      (definition73SerialOutput kind epsilon (p.1, Prod.swap p.2)) =
    (Measure.dirac (definition73SerialOutput kind epsilon p)).map
      (MeasurableEquiv.prodComm :
        (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
  rw [Measure.map_dirac' (MeasurableEquiv.prodComm :
    (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d)).measurable,
    definition73SerialOutput_branchSwap]
  rfl

/-- The same pushforward identity holds after weighting by the invariant
printed incoming flux. -/
theorem definition73FluxVectorKernel_branchSwap {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73FluxVectorKernel kind epsilon (p.1, Prod.swap p.2) =
      (definition73FluxVectorKernel kind epsilon p).map
        (MeasurableEquiv.prodComm :
          (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d)) := by
  change definition73IncomingFlux epsilon (p.1, Prod.swap p.2) •
      definition73VectorDiracKernel kind epsilon (p.1, Prod.swap p.2) =
    (definition73IncomingFlux epsilon p •
      definition73VectorDiracKernel kind epsilon p).map
        (MeasurableEquiv.prodComm :
          (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
  rw [definition73IncomingFlux_branchSwap,
    definition73VectorDiracKernel_branchSwap,
    Measure.map_smul _ MeasurableEquiv.prodComm.measurable.aemeasurable]

/-! ## Radial-time invariance -/

/-- Reversing both relative vectors leaves the strict incoming time set
unchanged. -/
theorem definition73IncomingTimes_neg_neg {d : ℕ} (x u : Velocity d) :
    definition73IncomingTimes (-x) (-u) = definition73IncomingTimes x u := by
  ext t
  unfold definition73IncomingTimes
  change ⟪-u, -x + t • (-u)⟫_ℝ < 0 ↔ ⟪u, x + t • u⟫_ℝ < 0
  have hsep : -x + t • (-u) = -(x + t • u) := by module
  rw [hsep, inner_neg_neg]

/-- The radial speed is invariant when both relative vectors are reversed. -/
theorem definition73RadialFlux_neg_neg {d : ℕ} (x u : Velocity d) (t : ℝ) :
    definition73RadialFlux (-x) (-u) t = definition73RadialFlux x u t := by
  unfold definition73RadialFlux
  have hsep : -x + t • (-u) = -(x + t • u) := by module
  rw [hsep, inner_neg_neg, norm_neg]

/-- The actual radial-time measure is invariant under simultaneous reversal
of relative position and relative velocity.  This is proved from the genuine
strict-contact and zero fibers, not from a fictitious density formula. -/
theorem definition73RadialTimeMeasure_neg_neg {d : ℕ} (x u : Velocity d)
    (epsilon : ℝ) :
    definition73RadialTimeMeasure (-x) (-u) epsilon =
      definition73RadialTimeMeasure x u epsilon := by
  by_cases hcontact : ∃ t ∈ definition73IncomingTimes x u,
      ‖x + t • u‖ = epsilon
  · obtain ⟨t, ht, hc⟩ := hcontact
    have ht' : t ∈ definition73IncomingTimes (-x) (-u) := by
      rw [definition73IncomingTimes_neg_neg]
      exact ht
    have hc' : ‖-x + t • (-u)‖ = epsilon := by
      have hsep : -x + t • (-u) = -(x + t • u) := by module
      rw [hsep, norm_neg, hc]
    rw [definition73RadialTimeMeasure_eq_invFlux_dirac ht' hc',
      definition73RadialTimeMeasure_eq_invFlux_dirac ht hc,
      definition73RadialFlux_neg_neg]
  · have hcontact' : ¬∃ t ∈ definition73IncomingTimes (-x) (-u),
        ‖-x + t • (-u)‖ = epsilon := by
      rintro ⟨t, ht, hc⟩
      apply hcontact
      have ht' : t ∈ definition73IncomingTimes x u := by
        rw [← definition73IncomingTimes_neg_neg x u]
        exact ht
      refine ⟨t, ht', ?_⟩
      have hsep : -x + t • (-u) = -(x + t • u) := by module
      rw [hsep, norm_neg] at hc
      exact hc
    rw [definition73RadialTimeMeasure_eq_zero _ _ _ hcontact',
      definition73RadialTimeMeasure_eq_zero _ _ _ hcontact]

/-- Swapping an incoming phase pair negates both relative vectors, hence the
radial-time kernel fiber is literally unchanged.  Its output is only time, so
there is no output branch coordinate to swap. -/
theorem definition73RadialTimeKernel_branchSwap {d : ℕ}
    (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    definition73RadialTimeKernel d
        ((z.2.1 - z.1.1, z.2.2 - z.1.2), epsilon) =
      definition73RadialTimeKernel d
        ((z.1.1 - z.2.1, z.1.2 - z.2.2), epsilon) := by
  change definition73RadialTimeMeasure (z.2.1 - z.1.1)
      (z.2.2 - z.1.2) epsilon =
    definition73RadialTimeMeasure (z.1.1 - z.2.1)
      (z.1.2 - z.2.2) epsilon
  have hx : z.2.1 - z.1.1 = -(z.1.1 - z.2.1) := by module
  have hu : z.2.2 - z.1.2 = -(z.1.2 - z.2.2) := by module
  rw [hx, hu, definition73RadialTimeMeasure_neg_neg]

/-! ## Strict-contact and assembled-fiber covariance -/

/-- Existence of a strict incoming contact is unchanged by simultaneous
branch exchange.  No contact time is selected. -/
theorem definition73StrictIncomingContact_branchSwap_iff {d : ℕ}
    (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    (∃ t ∈ definition73IncomingTimes (z.2.1 - z.1.1) (z.2.2 - z.1.2),
        ‖z.2.1 - z.1.1 + t • (z.2.2 - z.1.2)‖ = epsilon) ↔
      ∃ t ∈ definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2),
        ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon := by
  have hx : z.2.1 - z.1.1 = -(z.1.1 - z.2.1) := by module
  have hu : z.2.2 - z.1.2 = -(z.1.2 - z.2.2) := by module
  constructor
  · rintro ⟨t, ht, hc⟩
    have ht' : t ∈ definition73IncomingTimes
        (z.1.1 - z.2.1) (z.1.2 - z.2.2) := by
      rw [hx, hu, definition73IncomingTimes_neg_neg] at ht
      exact ht
    refine ⟨t, ht', ?_⟩
    have hsep : z.2.1 - z.1.1 + t • (z.2.2 - z.1.2) =
        -(z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)) := by module
    rw [hsep, norm_neg] at hc
    exact hc
  · rintro ⟨t, ht, hc⟩
    have ht' : t ∈ definition73IncomingTimes
        (z.2.1 - z.1.1) (z.2.2 - z.1.2) := by
      rw [hx, hu, definition73IncomingTimes_neg_neg]
      exact ht
    refine ⟨t, ht', ?_⟩
    have hsep : z.2.1 - z.1.1 + t • (z.2.2 - z.1.2) =
        -(z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)) := by module
    rw [hsep, norm_neg]
    exact hc

/-- In the original serial `(time, phase pair)` representation, swapping the
incoming branches pushes the assembled regular-contact fiber forward by the
corresponding outgoing branch swap. -/
theorem definition73RegularContactKernel_branchSwap {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    definition73RegularContactKernel d kind (epsilon, Prod.swap z) =
      (definition73RegularContactKernel d kind (epsilon, z)).map
        (definition73LocalTimePhaseBranchSwap d) := by
  by_cases hcontact : ∃ t ∈
      definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨t, ht, hc⟩ := hcontact
    have htSwap : t ∈ definition73IncomingTimes
        (z.2.1 - z.1.1) (z.2.2 - z.1.2) := by
      have hx : z.2.1 - z.1.1 = -(z.1.1 - z.2.1) := by module
      have hu : z.2.2 - z.1.2 = -(z.1.2 - z.2.2) := by module
      rw [hx, hu, definition73IncomingTimes_neg_neg]
      exact ht
    have hcSwap :
        ‖z.2.1 - z.1.1 + t • (z.2.2 - z.1.2)‖ = epsilon := by
      have hsep : z.2.1 - z.1.1 + t • (z.2.2 - z.1.2) =
          -(z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)) := by module
      rw [hsep, norm_neg, hc]
    rw [definition73RegularContactKernel_eq_dirac kind (Prod.swap z) htSwap hcSwap,
      definition73RegularContactKernel_eq_dirac kind z ht hc,
      Measure.map_dirac' (definition73LocalTimePhaseBranchSwap d).measurable]
    apply congrArg Measure.dirac
    change (t, definition73SerialOutput kind epsilon (t, Prod.swap z)) =
      (t, Prod.swap (definition73SerialOutput kind epsilon (t, z)))
    exact Prod.ext rfl (definition73SerialOutput_branchSwap kind epsilon (t, z))
  · have hswap : ¬∃ t ∈
        definition73IncomingTimes (z.2.1 - z.1.1) (z.2.2 - z.1.2),
        ‖z.2.1 - z.1.1 + t • (z.2.2 - z.1.2)‖ = epsilon :=
      fun hs => hcontact
        ((definition73StrictIncomingContact_branchSwap_iff epsilon z).mp hs)
    rw [definition73RegularContactKernel_eq_zero kind epsilon (Prod.swap z) hswap,
      definition73RegularContactKernel_eq_zero kind epsilon z hcontact,
      Measure.map_zero]

/-- After the independent `(time, phase)` to `(phase, time)` carrier reorder,
the same simultaneous branch relabeling pushes the phase--time fiber forward
by swapping only the phase-pair coordinate. -/
theorem definition73PhaseTimeRegularContactKernel_branchSwap {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    definition73PhaseTimeRegularContactKernel d kind (epsilon, Prod.swap z) =
      (definition73PhaseTimeRegularContactKernel d kind (epsilon, z)).map
        (definition73LocalPhaseTimeBranchSwap d) := by
  rw [definition73PhaseTimeRegularContactKernel_apply,
    definition73RegularContactKernel_branchSwap,
    definition73PhaseTimeRegularContactKernel_apply,
    Measure.map_map (definition73LocalTimePhaseSwap d).measurable
      (definition73LocalTimePhaseBranchSwap d).measurable]
  rw [Measure.map_map (definition73LocalPhaseTimeBranchSwap d).measurable
    (definition73LocalTimePhaseSwap d).measurable]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun _ => rfl

/-- Branch swap commutes with the separate carrier-order swap.  This is the
local representation square; neither side reverses bottom and top. -/
theorem definition73LocalBranchSwap_timePhase_commutes {d : ℕ}
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73LocalTimePhaseSwap d
        (definition73LocalTimePhaseBranchSwap d p) =
      definition73LocalPhaseTimeBranchSwap d
        (definition73LocalTimePhaseSwap d p) := rfl

end

end Boltzmann.Molecule
