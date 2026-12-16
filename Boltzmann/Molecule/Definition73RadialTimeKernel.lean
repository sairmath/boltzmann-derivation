module

public import Boltzmann.Molecule.Definition73RadialContactMeasure
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Joint measurability of the regular radial-time measure

The strict-incoming graph map preserves the incoming position and velocity
parameters and replaces time by the actual separation radius. Its genuine
measurable embedding extends reciprocal-flux Dirac measures by zero. The
result is identified pointwise with the radial-time measure constructed from
the exact strict-incoming Jacobian, not with a newly selected collision time.
Every fiber is finite and the resulting kernel is s-finite.

This file is confined to joint measurability and s-finiteness on the strict
incoming branch. It does not identify a physical collision indicator, does
not represent a Dirac delta by a function, and proves neither equation (7.15)
nor any statement about endpoint, grazing, tie, or simultaneous-collision
null sets. No uniform mass bound near grazing is claimed.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Keep both actual incoming parameters while changing time to radius on
the full strict-incoming domain. Empty domains, including dimension zero,
are permitted. -/
theorem measurableEmbedding_definition73JointIncomingRadius (d : ℕ) :
    MeasurableEmbedding (fun p :
        {p : (Velocity d × Velocity d) × ℝ //
          p.2 ∈ definition73IncomingTimes p.1.1 p.1.2} =>
      (p.1.1, ‖p.1.1.1 + p.1.2 • p.1.1.2‖)) := by
  change MeasurableEmbedding
    ({p : (Velocity d × Velocity d) × ℝ | ⟪p.1.2, p.1.1 + p.2 • p.1.2⟫_ℝ < 0}.domRestrict
      (fun p => (p.1, ‖p.1.1 + p.2 • p.1.2‖)))
  apply ContinuousOn.measurableEmbedding
    ((isOpen_lt (by fun_prop : Continuous (fun p : (Velocity d × Velocity d) × ℝ =>
      ⟪p.1.2, p.1.1 + p.2 • p.1.2⟫_ℝ)) continuous_const).measurableSet)
    (by fun_prop)
  intro first hfirst second hsecond heq
  have hparameters := congrArg Prod.fst heq
  have hradius := congrArg Prod.snd heq
  change first.1 = second.1 at hparameters
  apply Prod.ext hparameters
  rcases first with ⟨⟨x, u⟩, s⟩
  rcases second with ⟨⟨y, v⟩, t⟩
  dsimp only at hparameters hradius hfirst hsecond ⊢
  cases hparameters
  exact (strictAntiOn_definition73SeparationNorm x u).injOn hfirst hsecond hradius

/-- The existing radial-time measures are jointly measurable in both
incoming vectors and the requested radius. No contact-time choice is a premise. -/
theorem measurable_definition73RadialTimeMeasure (d : ℕ) :
    Measurable (fun p : (Velocity d × Velocity d) × ℝ =>
      definition73RadialTimeMeasure p.1.1 p.1.2 p.2) := by
  let S : Set ((Velocity d × Velocity d) × ℝ) :=
    {p | p.2 ∈ definition73IncomingTimes p.1.1 p.1.2}
  let phi : S → (Velocity d × Velocity d) × ℝ :=
    fun p => (p.1.1, ‖p.1.1.1 + p.1.2 • p.1.1.2‖)
  have hphi : MeasurableEmbedding phi := measurableEmbedding_definition73JointIncomingRadius d
  let g : S → Measure ℝ := fun p =>
    (definition73RadialFlux p.1.1.1 p.1.1.2 p.1.2)⁻¹ • Measure.dirac p.1.2
  have hg : Measurable g := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [g, Measure.smul_apply, smul_eq_mul]
    apply Measurable.mul
    · unfold definition73RadialFlux
      fun_prop
    · exact (Measure.measurable_coe hs).comp
        (Measure.measurable_dirac.comp (by fun_prop))
  have heq : (fun p : (Velocity d × Velocity d) × ℝ =>
      definition73RadialTimeMeasure p.1.1 p.1.2 p.2) =
        Function.extend phi g (fun _ => 0) := by
    funext p
    by_cases hp : ∃ a : S, phi a = p
    · obtain ⟨a, rfl⟩ := hp
      rw [hphi.injective.extend_apply]
      exact definition73RadialTimeMeasure_eq_invFlux_dirac a.2 rfl
    · rw [Function.extend_apply' _ _ _ hp]
      apply definition73RadialTimeMeasure_eq_zero
      rintro ⟨t, ht, hc⟩
      apply hp
      exact ⟨⟨(p.1, t), ht⟩, Prod.ext rfl hc⟩
  rw [heq]
  exact hphi.measurable_extend hg measurable_const

/-- A kernel whose every fiber is literally the existing regular radial-time
measure. Its parameter space includes the radius; no physical time window is
silently imposed. -/
def definition73RadialTimeKernel (d : ℕ) :
    Kernel ((Velocity d × Velocity d) × ℝ) ℝ where
  toFun p := definition73RadialTimeMeasure p.1.1 p.1.2 p.2
  measurable' := measurable_definition73RadialTimeMeasure d

private theorem incoming_radialFlux_ne_zero {d : ℕ} {x u : Velocity d} {t : ℝ}
    (ht : t ∈ definition73IncomingTimes x u) : definition73RadialFlux x u t ≠ 0 := by
  have hsep : x + t • u ≠ 0 := by
    intro hz
    simp [definition73IncomingTimes, hz] at ht
  have hn : ⟪u, x + t • u⟫_ℝ / ‖x + t • u‖ < 0 :=
    div_neg_of_neg_of_pos ht (norm_pos_iff.mpr hsep)
  have hpos : 0 < definition73RadialFlux x u t := by
    simpa only [definition73RadialFlux, min_eq_left hn.le] using
      (ENNReal.ofReal_pos.mpr (neg_pos.mpr hn))
  exact hpos.ne'

/-- Each actual time-measure fiber has finite mass, including the no-contact
zero branch. This is not a uniform bound near grazing. -/
theorem definition73RadialTimeKernel_mass_ne_top {d : ℕ}
    (p : (Velocity d × Velocity d) × ℝ) :
    definition73RadialTimeKernel d p univ ≠ ⊤ := by
  change definition73RadialTimeMeasure p.1.1 p.1.2 p.2 univ ≠ ⊤
  by_cases hp : ∃ t ∈ definition73IncomingTimes p.1.1 p.1.2,
      ‖p.1.1 + t • p.1.2‖ = p.2
  · obtain ⟨t, ht, hc⟩ := hp
    rw [definition73RadialTimeMeasure_eq_invFlux_dirac ht hc]
    simpa using ENNReal.inv_ne_top.mpr (incoming_radialFlux_ne_zero ht)
  · rw [definition73RadialTimeMeasure_eq_zero _ _ _ hp]
    simp

/-- Genuine s-finiteness of the joint kernel. A measured deterministic time
kernel is weighted by the proved finite mass of the actual fiber. The time
extension is used only to prove this identity, not to redefine contact. -/
theorem isSFiniteKernel_definition73RadialTimeKernel (d : ℕ) :
    IsSFiniteKernel (definition73RadialTimeKernel d) := by
  let S : Set ((Velocity d × Velocity d) × ℝ) :=
    {p | p.2 ∈ definition73IncomingTimes p.1.1 p.1.2}
  let phi : S → (Velocity d × Velocity d) × ℝ :=
    fun p => (p.1.1, ‖p.1.1.1 + p.1.2 • p.1.1.2‖)
  have hphi : MeasurableEmbedding phi := measurableEmbedding_definition73JointIncomingRadius d
  let time : ((Velocity d × Velocity d) × ℝ) → ℝ :=
    Function.extend phi (fun p => p.1.2) (fun _ => 0)
  have htime : Measurable time := hphi.measurable_extend (by fun_prop) measurable_const
  let base := Kernel.deterministic time htime
  let mass : ((Velocity d × Velocity d) × ℝ) → ℝ≥0∞ :=
    fun p => definition73RadialTimeKernel d p univ
  have hmass : Measurable mass := (definition73RadialTimeKernel d).measurable_coe .univ
  have hweight : Measurable (Function.uncurry (fun p (_ : ℝ) => mass p)) :=
    hmass.comp measurable_fst
  have heq : definition73RadialTimeKernel d =
      base.withDensity (fun p (_ : ℝ) => mass p) := by
    ext p : 1
    rw [Kernel.withDensity_apply _ hweight, Kernel.deterministic_apply, dirac_withDensity]
    by_cases hp : ∃ t ∈ definition73IncomingTimes p.1.1 p.1.2,
        ‖p.1.1 + t • p.1.2‖ = p.2
    · obtain ⟨t, ht, hc⟩ := hp
      have htimeAt : time p = t := by
        let a : S := ⟨(p.1, t), ht⟩
        have ha : phi a = p := Prod.ext rfl hc
        rw [← ha]
        exact hphi.injective.extend_apply _ _ a
      have hmeasure : definition73RadialTimeKernel d p =
          (definition73RadialFlux p.1.1 p.1.2 t)⁻¹ • Measure.dirac t :=
        definition73RadialTimeMeasure_eq_invFlux_dirac ht hc
      rw [htimeAt, hmeasure]
      simp [mass, hmeasure]
    · have hmeasure : definition73RadialTimeKernel d p = 0 :=
        definition73RadialTimeMeasure_eq_zero _ _ _ hp
      simp [mass, hmeasure]
  rw [heq]
  exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel base
    (fun p _ => definition73RadialTimeKernel_mass_ne_top p)

end

end Boltzmann.Molecule
