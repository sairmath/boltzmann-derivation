module

public import Boltzmann.Molecule.Definition73RegularContactPositionSurface
public import Boltzmann.Molecule.Definition73LocalPhaseTimeBridge
public import Boltzmann.HardSphere.CollisionMeasure
public import Boltzmann.Molecule.Definition73ReversedFluxSurfaceBound
public import Boltzmann.Molecule.Definition73CollisionSurfaceSliceIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Definition 7.3: the actual C outgoing-phase measure is nonsingular

Locked source: arXiv:2408.07818v3, equation (7.3), Remark 7.4(1),
and the local radial/time calculation (7.15), printed pages 64--66.
The existing regular C kernel is first integrated in its original first
position, using the proved fixed-radius surface formula. Only after that
change of coordinates is the normal fixed during velocity integration.
The genuine collision involution and the second-position translation give
the reversed-flux surface integral. Its actual zero/Dirac time fibers bound
the result by the original ordinary pair-phase volume.

Every reordering below is Tonelli for a proved measurable nonnegative test.
The contact surface retains its exact radius scaling and unnormalized area.
No input-dependent-normal measure preservation, input absolute continuity,
Markov normalization, finite test integral, or prefix marginal is assumed.
This concerns the actual local regular kernel, not physical grazing, a
global Delta identity, a cut-phase law, or same-component time-tie nullity.
Positive dimension and positive radius are the genuine surface hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem lintegral_phasePair_velocity_secondPosition_firstPosition
    {d : ℕ} {f : PhasePoint d × PhasePoint d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(volume : Measure (PhasePoint d × PhasePoint d))) =
      ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ x : Velocity d,
        f ((x, v.1), (b, v.2)) := by
  let e := HardSphere.phasePairReorder (d := d)
  have htest : Measurable (fun p ↦ f (e.symm p)) := hf.comp e.symm.measurable
  calc
    _ = ∫⁻ p, f (e.symm p) :=
      ((HardSphere.measurePreserving_phasePairReorder (d := d)).symm e).lintegral_comp
        hf |>.symm
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ x : Velocity d × Velocity d,
        f ((x.1, v.1), (x.2, v.2)) := by
      exact lintegral_prod_symm _ htest.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro v
      exact lintegral_prod_symm _
        (hf.comp (by fun_prop : Measurable
          (fun x : Velocity d × Velocity d ↦ ((x.1, v.1), (x.2, v.2))))).aemeasurable

private theorem lintegral_four_swap
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ]
    {F : (A × B) × (C × D) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, F ((a, b), (c, d)) ∂σ ∂ρ ∂ν ∂μ) =
      ∫⁻ c, ∫⁻ d, ∫⁻ a, ∫⁻ b, F ((a, b), (c, d)) ∂ν ∂μ ∂σ ∂ρ := by
  have hleft : Measurable (fun ab ↦ ∫⁻ cd, F (ab, cd) ∂ρ.prod σ) :=
    hF.lintegral_prod_right'
  have hright : Measurable (fun cd ↦ ∫⁻ ab, F (ab, cd) ∂μ.prod ν) :=
    hF.lintegral_prod_left'
  calc
    _ = ∫⁻ ab, ∫⁻ cd, F (ab, cd) ∂ρ.prod σ ∂μ.prod ν := by
      rw [lintegral_prod _ hleft.aemeasurable]
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro b
      exact (lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ cd, ∫⁻ ab, F (ab, cd) ∂μ.prod ν ∂ρ.prod σ :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      rw [lintegral_prod _ hright.aemeasurable]
      apply lintegral_congr
      intro c
      apply lintegral_congr
      intro d
      exact lintegral_prod _ (hF.comp measurable_prodMk_right).aemeasurable

private theorem incomingFlux_surface_input {d : ℕ} (epsilon : ℝ)
    (r v₁ v₂ b : Velocity d) (t : ℝ) :
    definition73IncomingFlux epsilon
        (t, ((r - t • (v₁ - v₂) + b, v₁), (b, v₂))) =
      ENNReal.ofReal (-min (⟪v₁ - v₂, r⟫_ℝ / epsilon) 0) := by
  have separation : (r - t • (v₁ - v₂) + b) - b + t • (v₁ - v₂) = r := by
    module
  simp only [definition73IncomingFlux, definition73ContactNormal,
    HardSphere.collisionCoefficient, separation, inner_smul_right]
  rw [div_eq_mul_inv, mul_comm epsilon⁻¹]

/-- Every measurable nonnegative outgoing-phase test of the actual C
regular kernel, integrated in the original ordinary incoming phase volume,
is bounded by that same test's ordinary outgoing phase integral. -/
theorem lintegral_definition73CollisionRegularContactKernel_outgoing_le
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {G : PhasePoint d × PhasePoint d → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z : PhasePoint d × PhasePoint d, ∫⁻ output, G output.2
      ∂definition73RegularContactKernel d .C (epsilon, z)) ≤
      ∫⁻ z, G z ∂(volume : Measure (PhasePoint d × PhasePoint d)) := by
  let σ := definition73RadialContactMeasure d epsilon
  letI : IsFiniteMeasure σ :=
    ⟨lt_top_iff_ne_top.mpr (definition73RadialContactMeasure_mass d epsilon).2⟩
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  have hkernel : Measurable (fun z : PhasePoint d × PhasePoint d ↦
      ∫⁻ output, G output.2 ∂definition73RegularContactKernel d .C (epsilon, z)) :=
    ((hG.comp measurable_snd).lintegral_kernel
      (κ := definition73RegularContactKernel d .C)).comp
        (measurable_const.prodMk measurable_id)
  let input : ((Velocity d × Velocity d) × Velocity d) × (ℝ × Velocity d) →
      ℝ × (PhasePoint d × PhasePoint d) := fun p ↦
    (p.2.1, ((p.2.2 - p.2.1 • (p.1.1.1 - p.1.1.2) + p.1.2, p.1.1.1),
      (p.1.2, p.1.1.2)))
  let F : ((Velocity d × Velocity d) × Velocity d) × (ℝ × Velocity d) → ℝ≥0∞ :=
    fun p ↦ definition73IncomingFlux epsilon (input p) *
      G (definition73SerialOutput .C epsilon (input p))
  let H : ((Velocity d × Velocity d) × Velocity d) × (ℝ × Velocity d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (-min (-⟪p.1.1.1 - p.1.1.2, p.2.2⟫_ℝ / epsilon) 0) *
      G ((p.2.2 - p.2.1 • (p.1.1.1 - p.1.1.2) + p.1.2, p.1.1.1),
        (p.1.2, p.1.1.2))
  have hinput : Measurable input := by dsimp only [input]; fun_prop
  have hflux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux definition73ContactNormal HardSphere.collisionCoefficient
    fun_prop
  have hF : Measurable F := (hflux.comp hinput).mul
    (hG.comp ((continuous_definition73SerialOutput .C epsilon).measurable.comp hinput))
  have hH : Measurable H := by
    dsimp only [H]
    refine Measurable.mul ?_ (hG.comp (by fun_prop))
    fun_prop
  have hsphere : ∀ᵐ r ∂σ, ‖r‖ = epsilon := by
    have hs : ∀ᵐ r ∂σ, r ∈ Metric.sphere (0 : Velocity d) epsilon := by
      rw [ae_iff]
      exact definition73RadialContactMeasure_compl_sphere he
    filter_upwards [hs] with r hr
    simpa only [Metric.mem_sphere, dist_zero_right] using hr
  calc
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ x : Velocity d,
        ∫⁻ output, G output.2 ∂definition73RegularContactKernel d .C
          (epsilon, ((x, v.1), (b, v.2))) :=
      lintegral_phasePair_velocity_secondPosition_firstPosition hkernel
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ t : ℝ,
        ∫⁻ r, F ((v, b), (t, r)) ∂σ := by
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro b
      simpa only [F, input, incomingFlux_surface_input] using
        lintegral_definition73RegularContactKernel_position_surface hd he .C b v.1 v.2
          (Q := fun p ↦ G p.2.2) (hG.comp (measurable_snd.comp measurable_snd))
    _ = ∫⁻ t : ℝ, ∫⁻ r, ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        F ((v, b), (t, r)) ∂volume ∂volume ∂σ :=
      lintegral_four_swap volume volume volume σ hF
    _ = ∫⁻ t : ℝ, ∫⁻ r, ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        H ((v, b), (t, r)) ∂volume ∂volume ∂σ := by
      apply lintegral_congr
      intro t
      apply lintegral_congr_ae
      filter_upwards [hsphere] with r hr
      exact lintegral_definition73CollisionSurfaceSlice_reversal he r hr t hG
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ t : ℝ,
        ∫⁻ r, H ((v, b), (t, r)) ∂σ :=
      (lintegral_four_swap volume volume volume σ hH).symm
    _ ≤ ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ x : Velocity d,
        G ((x + b, v.1), (b, v.2)) := by
      apply lintegral_mono
      intro v
      apply lintegral_mono
      intro b
      exact lintegral_definition73ReversedFluxSurface_le hd he (v.1 - v.2)
        (G := fun x : Velocity d ↦ G ((x + b, v.1), (b, v.2))) (by fun_prop)
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ x : Velocity d,
        G ((x, v.1), (b, v.2)) := by
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro b
      have htranslated : Measurable (fun x : Velocity d ↦ G ((x, v.1), (b, v.2))) :=
        hG.comp (by fun_prop)
      exact (measurePreserving_add_right (volume : Measure (Velocity d)) b).lintegral_comp
        htranslated
    _ = _ := (lintegral_phasePair_velocity_secondPosition_firstPosition hG).symm

/-- The genuine C phase--time kernel, integrated in ordinary pair-phase
volume and then forgetting only time, is dominated by that same volume. -/
theorem definition73CollisionRegularContactKernel_outgoing_le_volume
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (((definition73PhaseTimeRegularContactKernel d .C).comap
        (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
        (measurable_const.prodMk measurable_id)) ∘ₘ
          (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.fst ≤
      (volume : Measure (PhasePoint d × PhasePoint d)) := by
  let κ : Kernel (PhasePoint d × PhasePoint d) ((PhasePoint d × PhasePoint d) × ℝ) :=
    (definition73PhaseTimeRegularContactKernel d .C).comap
      (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
      (measurable_const.prodMk measurable_id)
  change (κ ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.fst ≤ volume
  apply Measure.le_iff.mpr
  intro s hs
  let G : PhasePoint d × PhasePoint d → ℝ≥0∞ := s.indicator 1
  have hG : Measurable G := measurable_const.indicator hs
  have fiber (z : PhasePoint d × PhasePoint d) :
      κ z (Prod.fst ⁻¹' s) =
        ∫⁻ output, G output.2 ∂definition73RegularContactKernel d .C (epsilon, z) := by
    change definition73PhaseTimeRegularContactKernel d .C (epsilon, z) (Prod.fst ⁻¹' s) = _
    rw [definition73PhaseTimeRegularContactKernel_apply,
      Measure.map_apply (definition73LocalTimePhaseSwap d).measurable
        (hs.preimage measurable_fst)]
    change definition73RegularContactKernel d .C (epsilon, z) (Prod.snd ⁻¹' s) =
      ∫⁻ output, (Prod.snd ⁻¹' s).indicator 1 output
        ∂definition73RegularContactKernel d .C (epsilon, z)
    exact (lintegral_indicator_one (hs.preimage measurable_snd)).symm
  rw [Measure.map_apply measurable_fst hs,
    Measure.bind_apply (hs.preimage measurable_fst) κ.aemeasurable]
  calc
    _ = ∫⁻ z : PhasePoint d × PhasePoint d, ∫⁻ output, G output.2
        ∂definition73RegularContactKernel d .C (epsilon, z) := lintegral_congr fiber
    _ ≤ ∫⁻ z, G z ∂(volume : Measure (PhasePoint d × PhasePoint d)) :=
      lintegral_definition73CollisionRegularContactKernel_outgoing_le hd he hG
    _ = volume s := lintegral_indicator_one hs

/-- In particular the actual C outgoing-phase marginal charges no ordinary
pair-phase null set. This follows from the proved domination, not from an
absolute-continuity assumption on the singular phase--time fibers. -/
theorem definition73CollisionRegularContactKernel_outgoing_absolutelyContinuous_volume
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (((definition73PhaseTimeRegularContactKernel d .C).comap
        (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
        (measurable_const.prodMk measurable_id)) ∘ₘ
          (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.fst ≪
      (volume : Measure (PhasePoint d × PhasePoint d)) :=
  Measure.absolutelyContinuous_of_le
    (definition73CollisionRegularContactKernel_outgoing_le_volume hd he)

end

end Boltzmann.Molecule
