module

public import Boltzmann.Molecule.Definition73LocalPhaseTimeBridge
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: nonsingularity of the actual O outgoing-phase marginal

Locked source: arXiv:2408.07818v3, Definition 7.3(2b), equation (7.4),
printed page 64. The two ordered outgoing phases of an O atom equal its
two ordered incoming phases. Here this literal equality is applied to the
existing strict-incoming regular-contact kernel, not to a replacement kernel.

The actual phase--time fiber is either zero or a Dirac mass at the unchanged
phase pair and its actual contact time. Consequently its phase marginal is
bounded by the Dirac mass at the input. Integrating the actual kernel against
any input measure gives an outgoing-phase measure bounded by that same input
measure. In particular ordinary pair-phase volume gives a nonsingular
outgoing marginal. The event-time fiber is not replaced by ordinary time
volume, and no absolute-continuity or normalization premise is supplied.

All dimensions and real diameters are retained, including zero fibers. This
is only the O local regular-kernel result: it does not prove the analogous C
scattering result, a prefix marginal theorem, or same-component time-tie
nullity, and it makes no physical grazing or full-Delta identification.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual O phase--time fiber, after forgetting only its time, is
bounded by the Dirac mass at the literal ordered incoming phase pair. -/
theorem definition73OverlapRegularContactKernel_map_phase_le_dirac
    {d : ℕ} (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    (definition73PhaseTimeRegularContactKernel d .O (epsilon, z)).map Prod.fst ≤
      Measure.dirac z := by
  by_cases hcontact : ∃ t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨t, ht, hc⟩ := hcontact
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac .O z ht hc,
      Measure.map_dirac' measurable_fst]
    exact le_rfl
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero .O epsilon z hcontact,
      Measure.map_zero]
    exact bot_le

/-- Integrating the actual O phase--time kernel and then reading its outgoing
phases cannot increase the original input measure. Kernel composition here
is the literal measurable-kernel integral; no s-finite fallback, Markov, or
finite-measure assumption is used. -/
theorem definition73OverlapRegularContactKernel_outgoing_le
    {d : ℕ} (epsilon : ℝ) (μ : Measure (PhasePoint d × PhasePoint d)) :
    (((definition73PhaseTimeRegularContactKernel d .O).comap
        (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
        (measurable_const.prodMk measurable_id)) ∘ₘ μ).map Prod.fst ≤ μ := by
  let κ : Kernel (PhasePoint d × PhasePoint d)
      ((PhasePoint d × PhasePoint d) × ℝ) :=
    (definition73PhaseTimeRegularContactKernel d .O).comap
      (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
      (measurable_const.prodMk measurable_id)
  change (κ ∘ₘ μ).map Prod.fst ≤ μ
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply measurable_fst hs,
    Measure.bind_apply (hs.preimage measurable_fst) κ.aemeasurable]
  calc
    (∫⁻ z, κ z (Prod.fst ⁻¹' s) ∂μ) ≤
        ∫⁻ z, (Measure.dirac z) s ∂μ := by
      apply lintegral_mono
      intro z
      have hphase := definition73OverlapRegularContactKernel_map_phase_le_dirac
        epsilon z
      have hset := hphase s
      rw [Measure.map_apply measurable_fst hs] at hset
      exact hset
    _ = μ s := by
      simp_rw [Measure.dirac_apply' _ hs]
      exact lintegral_indicator_one hs

/-- The actual O outgoing-phase marginal under ordinary pair-phase volume
is absolutely continuous with respect to that very volume. In particular,
every ordinary phase-null set has zero outgoing mass, without a null-set
transport assumption through the singular phase--time fibers. -/
theorem definition73OverlapRegularContactKernel_outgoing_absolutelyContinuous_volume
    {d : ℕ} (epsilon : ℝ) :
    (((definition73PhaseTimeRegularContactKernel d .O).comap
        (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
        (measurable_const.prodMk measurable_id)) ∘ₘ
          (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.fst ≪
      (volume : Measure (PhasePoint d × PhasePoint d)) :=
  Measure.absolutelyContinuous_of_le
    (definition73OverlapRegularContactKernel_outgoing_le (d := d) epsilon
      (volume : Measure (PhasePoint d × PhasePoint d)))

end

end Boltzmann.Molecule
