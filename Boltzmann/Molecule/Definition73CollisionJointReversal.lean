module

public import Boltzmann.Molecule.Definition73CollisionJointSurfaceReversal
public import Boltzmann.Molecule.Definition73RegularContactPositionSurface
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Exact joint reversal of the genuine regular C contact law

Locked source: equations (7.3) and (7.15), Remark 7.7, and the fixed-end
interpretation in Definition 7.3(4), printed pages 64--67. The local joint
law retains the SAME measurable nonnegative test of the original incoming
pair, signed event time, and ordered outgoing pair.

Ordinary incoming pair volume followed by the existing regular C kernel is
exactly ordinary outgoing pair volume followed by a constructed reverse
kernel. That reverse kernel is the existing strict-incoming C kernel at the
velocity-reversed outgoing pair, pushed forward by simultaneous reversal
of time and BOTH output velocities. Positions are not reversed or swapped.
The surface substitution, fixed-normal collision involution, and genuine
radial-time disintegration retain the actual zero/Dirac contact density.
There is no domination step, singleton restriction, Markov assumption,
extra event-existence assumption, or supplied target measure equality.

The positive dimension and radius are the unchanged hypotheses of the
existing surface disintegration. No O reversal, arbitrary-fixed-end global
operator, unrestricted Delta product, or Proposition 8.14 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CollisionJointReversal

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace ProbabilityTheory
open CollisionJointSurfaceReversal

noncomputable section

/-- Reverse both velocities of the ordered phase pair, leaving both
zero-time positions and the serial order unchanged. -/
def reversePair {d : ℕ} (z : PhasePoint d × PhasePoint d) :
    PhasePoint d × PhasePoint d :=
  ((z.1.1, -z.1.2), (z.2.1, -z.2.2))

theorem measurable_reversePair {d : ℕ} : Measurable (reversePair (d := d)) := by
  unfold reversePair
  fun_prop

theorem reversePair_involutive {d : ℕ} : Function.Involutive (reversePair (d := d)) := by
  intro z
  simp only [reversePair, neg_neg, Prod.mk.eta]

/-- The time-and-phase map used on the real reverse collision output. -/
def reverseOutput {d : ℕ} (p : ℝ × (PhasePoint d × PhasePoint d)) :
    ℝ × (PhasePoint d × PhasePoint d) :=
  (-p.1, reversePair p.2)

theorem measurable_reverseOutput {d : ℕ} : Measurable (reverseOutput (d := d)) :=
  measurable_fst.neg.prodMk (measurable_reversePair.comp measurable_snd)

private theorem postVelocity_neg_both {d : ℕ} (v w omega : Velocity d) :
    HardSphere.postVelocity (-v) (-w) omega = -HardSphere.postVelocity v w omega := by
  unfold HardSphere.postVelocity HardSphere.collisionCoefficient
  have he : -v - -w = -(v - w) := by module
  rw [he, inner_neg_left]
  module

private theorem postPartnerVelocity_neg_both {d : ℕ} (v w omega : Velocity d) :
    HardSphere.postPartnerVelocity (-v) (-w) omega =
      -HardSphere.postPartnerVelocity v w omega := by
  unfold HardSphere.postPartnerVelocity HardSphere.collisionCoefficient
  have he : -v - -w = -(v - w) := by module
  rw [he, inner_neg_left]
  module

/-- The incoming pair recovered by the exact surface change of variables is
the velocity-reversed output of the real C update at reversed time. The
position shear is retained, and the equality holds before any contact or
sign restriction. -/
theorem recoveredIncoming_eq_reverseSerial {d : ℕ} (epsilon : ℝ)
    (r : Velocity d) (t : ℝ) (w : Velocity d × Velocity d) (b : Velocity d) :
    recoveredIncoming epsilon r t w b =
      reversePair (definition73SerialOutput .C epsilon
        (-t, reversePair (surfacePhasePair r t w b))) := by
  have hnormal : definition73ContactNormal epsilon
      (-t, reversePair (surfacePhasePair r t w b)) = epsilon⁻¹ • r := by
    unfold definition73ContactNormal reversePair surfacePhasePair
    congr 1
    module
  unfold definition73SerialOutput
  rw [hnormal]
  simp only [reversePair, surfacePhasePair,
    postVelocity_neg_both, postPartnerVelocity_neg_both, neg_neg]
  unfold recoveredIncoming surfacePhasePair reversedSecondPositionShift HardSphere.collisionMap
  apply Prod.ext <;> apply Prod.ext
  · module
  · rfl
  · module
  · rfl

/-- Genuine outgoing-conditioned reverse kernel: use the existing C kernel
on the velocity-reversed top input, and undo the signed time and velocity
reversal on its output. Its no-contact fibers are still zero. -/
def reverseContactKernel (d : ℕ) (epsilon : ℝ) :
    Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
  ((definition73RegularContactKernel d .C).comap
    (fun z : PhasePoint d × PhasePoint d => (epsilon, reversePair z))
    (measurable_const.prodMk measurable_reversePair)).map reverseOutput

theorem reverseContactKernel_apply (d : ℕ) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) :
    reverseContactKernel d epsilon z =
      (definition73RegularContactKernel d .C (epsilon, reversePair z)).map reverseOutput := by
  rw [reverseContactKernel, Kernel.map_apply _ measurable_reverseOutput, Kernel.comap_apply]

theorem isSFiniteKernel_reverseContactKernel (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (reverseContactKernel d epsilon) := by
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  unfold reverseContactKernel
  infer_instance

private theorem lintegral_phasePair_velocity_secondPosition_firstPosition
    {d : ℕ} {f : PhasePoint d × PhasePoint d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(volume : Measure (PhasePoint d × PhasePoint d))) =
      ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ x : Velocity d,
        f ((x, v.1), (b, v.2)) := by
  let e := HardSphere.phasePairReorder (d := d)
  have htest : Measurable (fun p => f (e.symm p)) := hf.comp e.symm.measurable
  calc
    _ = ∫⁻ p, f (e.symm p) :=
      ((HardSphere.measurePreserving_phasePairReorder (d := d)).symm e).lintegral_comp
        hf |>.symm
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ x : Velocity d × Velocity d,
        f ((x.1, v.1), (x.2, v.2)) := lintegral_prod_symm _ htest.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro v
      exact lintegral_prod_symm _
        (hf.comp (by fun_prop : Measurable
          (fun x : Velocity d × Velocity d => ((x.1, v.1), (x.2, v.2))))).aemeasurable

private theorem lintegral_four_swap
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (mu : Measure A) (nu : Measure B) (rho : Measure C) (sigma : Measure D)
    [SFinite mu] [SFinite nu] [SFinite rho] [SFinite sigma]
    {F : (A × B) × (C × D) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, F ((a, b), (c, d)) ∂sigma ∂rho ∂nu ∂mu) =
      ∫⁻ c, ∫⁻ d, ∫⁻ a, ∫⁻ b, F ((a, b), (c, d)) ∂nu ∂mu ∂sigma ∂rho := by
  have hleft : Measurable (fun ab => ∫⁻ cd, F (ab, cd) ∂rho.prod sigma) :=
    hF.lintegral_prod_right'
  have hright : Measurable (fun cd => ∫⁻ ab, F (ab, cd) ∂mu.prod nu) :=
    hF.lintegral_prod_left'
  calc
    _ = ∫⁻ ab, ∫⁻ cd, F (ab, cd) ∂rho.prod sigma ∂mu.prod nu := by
      rw [lintegral_prod _ hleft.aemeasurable]
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro b
      exact (lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ cd, ∫⁻ ab, F (ab, cd) ∂mu.prod nu ∂rho.prod sigma :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      rw [lintegral_prod _ hright.aemeasurable]
      apply lintegral_congr
      intro c
      apply lintegral_congr
      intro d
      exact lintegral_prod _ (hF.comp measurable_prodMk_right).aemeasurable

private theorem incomingFlux_surface_input {d : ℕ} (epsilon : ℝ)
    (r : Velocity d) (t : ℝ) (v : Velocity d × Velocity d) (b : Velocity d) :
    definition73IncomingFlux epsilon (t, surfacePhasePair r t v b) =
      ENNReal.ofReal (-min (⟪v.1 - v.2, r⟫_ℝ / epsilon) 0) := by
  have separation : (r - t • (v.1 - v.2) + b) - b + t • (v.1 - v.2) = r := by
    module
  simp only [surfacePhasePair, definition73IncomingFlux, definition73ContactNormal,
    HardSphere.collisionCoefficient, separation, inner_smul_right]
  rw [div_eq_mul_inv, mul_comm epsilon⁻¹]

/-- Exact joint law with the SAME test of time, original bottom phases,
and actual top phases. Both branches, the position shear, flux and the
no-contact zero fiber survive the outgoing-conditioned disintegration. -/
theorem lintegral_collisionRegularContact_joint_reversal
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ z : PhasePoint d × PhasePoint d, ∫⁻ output, Q (output.1, (z, output.2))
      ∂definition73RegularContactKernel d .C (epsilon, z)) =
      ∫⁻ z : PhasePoint d × PhasePoint d, ∫⁻ output,
        Q (-output.1, (reversePair output.2, z))
          ∂definition73RegularContactKernel d .C (epsilon, reversePair z) := by
  let sigma := definition73RadialContactMeasure d epsilon
  letI : IsFiniteMeasure sigma :=
    ⟨lt_top_iff_ne_top.mpr (definition73RadialContactMeasure_mass d epsilon).2⟩
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  let forward : Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d .C).comap
      (fun z : PhasePoint d × PhasePoint d => (epsilon, z))
      (measurable_const.prodMk measurable_id)
  let backward : Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d .C).comap
      (fun z : PhasePoint d × PhasePoint d => (epsilon, reversePair z))
      (measurable_const.prodMk measurable_reversePair)
  have hkernel : Measurable (fun z : PhasePoint d × PhasePoint d =>
      ∫⁻ output, Q (output.1, (z, output.2))
        ∂definition73RegularContactKernel d .C (epsilon, z)) := by
    have coordinatesMeasurable : Measurable (fun p : (PhasePoint d × PhasePoint d) ×
        (ℝ × (PhasePoint d × PhasePoint d)) => (p.2.1, (p.1, p.2.2))) := by
      fun_prop
    exact (hQ.comp coordinatesMeasurable).lintegral_kernel_prod_right' (κ := forward)
  have hreverse : Measurable (fun z : PhasePoint d × PhasePoint d =>
      ∫⁻ output, Q (-output.1, (reversePair output.2, z))
        ∂definition73RegularContactKernel d .C (epsilon, reversePair z)) := by
    have hcoordinates : Measurable (fun p : (PhasePoint d × PhasePoint d) ×
        (ℝ × (PhasePoint d × PhasePoint d)) => (-p.2.1, (reversePair p.2.2, p.1))) :=
      (measurable_fst.comp measurable_snd).neg.prodMk
        ((measurable_reversePair.comp (measurable_snd.comp measurable_snd)).prodMk
          measurable_fst)
    exact (hQ.comp hcoordinates).lintegral_kernel_prod_right' (κ := backward)
  let input : ((Velocity d × Velocity d) × Velocity d) × (ℝ × Velocity d) →
      ℝ × (PhasePoint d × PhasePoint d) := fun p =>
    (p.2.1, surfacePhasePair p.2.2 p.2.1 p.1.1 p.1.2)
  let F : ((Velocity d × Velocity d) × Velocity d) × (ℝ × Velocity d) → ℝ≥0∞ :=
    fun p => definition73IncomingFlux epsilon (input p) *
      Q (p.2.1, ((input p).2, definition73SerialOutput .C epsilon (input p)))
  let H : ((Velocity d × Velocity d) × Velocity d) × (ℝ × Velocity d) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (-min (-⟪p.1.1.1 - p.1.1.2, p.2.2⟫_ℝ / epsilon) 0) *
      Q (p.2.1, (recoveredIncoming epsilon p.2.2 p.2.1 p.1.1 p.1.2,
        surfacePhasePair p.2.2 p.2.1 p.1.1 p.1.2))
  have hinput : Measurable input := by dsimp only [input, surfacePhasePair]; fun_prop
  have hflux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux definition73ContactNormal HardSphere.collisionCoefficient
    fun_prop
  have hF : Measurable F := (hflux.comp hinput).mul
    (hQ.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp hinput).prodMk
        ((continuous_definition73SerialOutput .C epsilon).measurable.comp hinput))))
  have hH : Measurable H := by
    dsimp only [H]
    refine Measurable.mul ?_ (hQ.comp ?_)
    · fun_prop
    · unfold recoveredIncoming surfacePhasePair reversedSecondPositionShift
        HardSphere.collisionMap HardSphere.postVelocity HardSphere.postPartnerVelocity
        HardSphere.collisionCoefficient
      fun_prop
  have hsphere : ∀ᵐ r ∂sigma, ‖r‖ = epsilon := by
    have hs : ∀ᵐ r ∂sigma, r ∈ Metric.sphere (0 : Velocity d) epsilon := by
      rw [ae_iff]
      exact definition73RadialContactMeasure_compl_sphere he
    filter_upwards [hs] with r hr
    simpa only [Metric.mem_sphere, dist_zero_right] using hr
  calc
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ x : Velocity d,
        ∫⁻ output, Q (output.1, (((x, v.1), (b, v.2)), output.2))
          ∂definition73RegularContactKernel d .C (epsilon, ((x, v.1), (b, v.2))) :=
      lintegral_phasePair_velocity_secondPosition_firstPosition hkernel
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ t : ℝ,
        ∫⁻ r, F ((v, b), (t, r)) ∂sigma := by
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro b
      have htest : Measurable (fun p : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) =>
          Q (p.2.1, (((p.1, v.1), (b, v.2)), p.2.2))) := hQ.comp (by fun_prop)
      dsimp only [F, input]
      simp_rw [incomingFlux_surface_input]
      exact lintegral_definition73RegularContactKernel_position_surface hd he .C b v.1 v.2 htest
    _ = ∫⁻ t : ℝ, ∫⁻ r, ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        F ((v, b), (t, r)) ∂volume ∂volume ∂sigma :=
      lintegral_four_swap volume volume volume sigma hF
    _ = ∫⁻ t : ℝ, ∫⁻ r, ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        H ((v, b), (t, r)) ∂volume ∂volume ∂sigma := by
      apply lintegral_congr
      intro t
      apply lintegral_congr_ae
      filter_upwards [hsphere] with r hr
      exact lintegral_collisionSurfaceSlice_joint_reversal he r hr t hQ
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ t : ℝ,
        ∫⁻ r, H ((v, b), (t, r)) ∂sigma :=
      (lintegral_four_swap volume volume volume sigma hH).symm
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ x : Velocity d,
        ∫⁻ output, Q (-output.1, (reversePair output.2, ((x + b, v.1), (b, v.2))))
          ∂definition73RegularContactKernel d .C
            (epsilon, reversePair ((x + b, v.1), (b, v.2))) := by
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro b
      let G : Velocity d × ℝ → ℝ≥0∞ := fun p =>
        Q (p.2, (recoveredIncoming epsilon (p.1 + p.2 • (v.1 - v.2)) p.2 v b,
          ((p.1 + b, v.1), (b, v.2))))
      have hG : Measurable G := by
        apply hQ.comp
        unfold recoveredIncoming surfacePhasePair reversedSecondPositionShift
          HardSphere.collisionMap HardSphere.postVelocity HardSphere.postPartnerVelocity
          HardSphere.collisionCoefficient
        fun_prop
      calc
        _ = ∫⁻ x, ∫⁻ s, G (x, -s)
            ∂(definition73RadialTimeMeasure x (-(v.1 - v.2)) epsilon).withDensity
              (definition73RadialFlux x (-(v.1 - v.2))) := by
          simpa only [G, H, sub_add_cancel, surfacePhasePair] using
            lintegral_reversedFluxSurface_eq_radialTime hd he (v.1 - v.2) hG
        _ = _ := by
          apply lintegral_congr
          intro x
          let top : PhasePoint d × PhasePoint d := ((x + b, v.1), (b, v.2))
          have htest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
              Q (-output.1, (reversePair output.2, top))) :=
            hQ.comp (measurable_fst.neg.prodMk
              ((measurable_reversePair.comp measurable_snd).prodMk measurable_const))
          have houtput : Measurable (fun s : ℝ =>
              (s, definition73SerialOutput .C epsilon (s, reversePair top))) :=
            measurable_id.prodMk
              ((continuous_definition73SerialOutput .C epsilon).measurable.comp
                (measurable_id.prodMk measurable_const))
          rw [definition73RegularContactKernel_eq_radialTimeFlux_pushforward .C epsilon
            (reversePair top), lintegral_map htest houtput]
          have hrelative : (reversePair top).1.1 - (reversePair top).2.1 = x := by
            simp only [top, reversePair, add_sub_cancel_right]
          have hvelocity : (reversePair top).1.2 - (reversePair top).2.2 = -(v.1 - v.2) := by
            dsimp only [top, reversePair]
            module
          rw [hrelative, hvelocity]
          apply lintegral_congr
          intro s
          have hsurface : surfacePhasePair (x + (-s) • (v.1 - v.2)) (-s) v b = top := by
            simp only [surfacePhasePair, top, add_sub_cancel_right]
          simp only [G, recoveredIncoming_eq_reverseSerial, hsurface, neg_neg]
          rfl
    _ = ∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d, ∫⁻ x : Velocity d,
        ∫⁻ output, Q (-output.1, (reversePair output.2, ((x, v.1), (b, v.2))))
          ∂definition73RegularContactKernel d .C
            (epsilon, reversePair ((x, v.1), (b, v.2))) := by
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro b
      have htranslated : Measurable (fun x : Velocity d =>
          ∫⁻ output, Q (-output.1, (reversePair output.2, ((x, v.1), (b, v.2))))
            ∂definition73RegularContactKernel d .C
              (epsilon, reversePair ((x, v.1), (b, v.2)))) :=
        hreverse.comp (by fun_prop)
      exact (measurePreserving_add_right (volume : Measure (Velocity d)) b).lintegral_comp
        htranslated
    _ = _ := (lintegral_phasePair_velocity_secondPosition_firstPosition hreverse).symm

/-- The same exact joint identity expressed using the constructed reverse
kernel itself, whose output is the original signed time and original bottom
pair. It is a measure disintegration identity, not restriction to a singleton. -/
theorem lintegral_collisionRegularContact_eq_reverseContactKernel
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ z : PhasePoint d × PhasePoint d, ∫⁻ output, Q (output.1, (z, output.2))
      ∂definition73RegularContactKernel d .C (epsilon, z)) =
      ∫⁻ z : PhasePoint d × PhasePoint d, ∫⁻ output, Q (output.1, (output.2, z))
        ∂reverseContactKernel d epsilon z := by
  rw [lintegral_collisionRegularContact_joint_reversal hd he hQ]
  apply lintegral_congr
  intro z
  have testMeasurable : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      Q (output.1, (output.2, z))) :=
    hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  rw [reverseContactKernel_apply, lintegral_map testMeasurable measurable_reverseOutput]
  rfl

/-- Equality of the genuine joint measures on `(time,(bottom,top))`.
Both ordinary base volumes are native ordered pair-phase volume, and the
two conditional kernels are the actual forward and constructed reverse
regular contact kernels. -/
theorem collisionRegularContact_jointMeasure_reversal
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ((volume : Measure (PhasePoint d × PhasePoint d)) ⊗ₘ
      (definition73RegularContactKernel d .C).comap
        (fun z : PhasePoint d × PhasePoint d => (epsilon, z))
        (measurable_const.prodMk measurable_id)).map
      (fun p : (PhasePoint d × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d)) =>
        (p.2.1, (p.1, p.2.2))) =
      ((volume : Measure (PhasePoint d × PhasePoint d)) ⊗ₘ
        reverseContactKernel d epsilon).map
          (fun p : (PhasePoint d × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d)) =>
            (p.2.1, (p.2.2, p.1))) := by
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  letI : IsSFiniteKernel (reverseContactKernel d epsilon) :=
    isSFiniteKernel_reverseContactKernel d epsilon
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hforward : Measurable (fun p : (PhasePoint d × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d)) => (p.2.1, (p.1, p.2.2))) := by fun_prop
  have hbackward : Measurable (fun p : (PhasePoint d × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d)) => (p.2.1, (p.2.2, p.1))) := by fun_prop
  have forwardTest : Measurable (fun p : (PhasePoint d × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d)) => Q (p.2.1, (p.1, p.2.2))) := hQ.comp hforward
  have backwardTest : Measurable (fun p : (PhasePoint d × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d)) => Q (p.2.1, (p.2.2, p.1))) := hQ.comp hbackward
  rw [lintegral_map hQ hforward, lintegral_map hQ hbackward,
    Measure.lintegral_compProd forwardTest, Measure.lintegral_compProd backwardTest]
  exact lintegral_collisionRegularContact_eq_reverseContactKernel hd he hQ

end
end Boltzmann.Molecule.CollisionJointReversal
