module

public import Boltzmann.Molecule.Definition73RegularContactPositionSurface
public import Boltzmann.Molecule.Definition73LocalPhaseTimeBridge
public import Boltzmann.HardSphere.CollisionMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Definition 7.3: ordinary-input local contact laws have nonsingular times

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), Remark 7.4(1),
and the local calculation (7.15), printed pages 64--66. The existing regular
C/O kernel is integrated first in its original first incoming position.
Its proved position/surface formula then makes a measurable ordinary-time
null window vanish. This is an actual coarea calculation, not the pullback
of an ambient null set through a singular Dirac fiber.

The exact phase-pair volume reordering and Tonelli integrate all remaining
original positions and velocities. Consequently the actual phase--time law
integrated against ordinary incoming pair-phase volume has time marginal
absolutely continuous with respect to ordinary real-time volume. The product
of two such integrated local laws gives zero mass to equal output times,
by their genuine singleton sections. No actual history law is assumed to
be this product, and no global or first-tie nullity is claimed.

Both atom kinds, all real times, equal velocities, genuine zero fibers and
infinite nonnegative integrals are retained. Positive dimension and radius
are precisely the hypotheses of the actual position/surface formula.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem lintegral_pair_velocity_secondPosition_firstPosition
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
        f ((x.1, v.1), (x.2, v.2)) :=
      lintegral_prod_symm _ htest.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro v
      exact lintegral_prod_symm _
        (hf.comp (by fun_prop : Measurable
          (fun x : Velocity d × Velocity d ↦ ((x.1, v.1), (x.2, v.2))))).aemeasurable

/-- An ordinary-time null window has zero actual local contact mass after
integration in the original first position, with all other inputs fixed. -/
theorem lintegral_definition73RegularContactKernel_position_time_null
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (b v₁ v₂ : Velocity d) {I : Set ℝ}
    (hI : MeasurableSet I) (hnull : (volume : Measure ℝ) I = 0) :
    (∫⁻ x : Velocity d,
      definition73RegularContactKernel d kind (epsilon, ((x, v₁), (b, v₂)))
        (Prod.fst ⁻¹' I)) = 0 := by
  have restricted : (volume : Measure ℝ).restrict I = 0 :=
    Measure.restrict_eq_zero.mpr hnull
  have formula := setLIntegral_definition73RegularContactKernel_position_surface
    hd he kind b v₁ v₂ hI
    (Q := fun _ : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) ↦ 1)
    measurable_const
  simpa only [lintegral_one, Measure.restrict_apply_univ, restricted,
    lintegral_zero_measure] using formula

/-- The same time-window nullity holds after integration in the complete
original incoming pair-phase volume, not in a substituted time volume. -/
theorem lintegral_definition73RegularContactKernel_time_null
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) {I : Set ℝ} (hI : MeasurableSet I)
    (hnull : (volume : Measure ℝ) I = 0) :
    (∫⁻ z : PhasePoint d × PhasePoint d,
      definition73RegularContactKernel d kind (epsilon, z) (Prod.fst ⁻¹' I)) = 0 := by
  have hmass : Measurable (fun z : PhasePoint d × PhasePoint d ↦
      definition73RegularContactKernel d kind (epsilon, z) (Prod.fst ⁻¹' I)) :=
    ((definition73RegularContactKernel d kind).measurable_coe
      (measurable_fst hI)).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_pair_velocity_secondPosition_firstPosition hmass]
  have inner (v : Velocity d × Velocity d) (b : Velocity d) :
      (∫⁻ x : Velocity d,
        definition73RegularContactKernel d kind (epsilon, ((x, v.1), (b, v.2)))
          (Prod.fst ⁻¹' I)) = 0 :=
    lintegral_definition73RegularContactKernel_position_time_null
      hd he kind b v.1 v.2 hI hnull
  simp_rw [inner, lintegral_zero]

/-- The time marginal of the actual local phase--time kernel integrated
against ordinary incoming pair-phase volume is absolutely continuous. -/
theorem definition73PhaseTimeRegularContactKernel_time_absolutelyContinuous_volume
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (kind : AtomKind) :
    (((definition73PhaseTimeRegularContactKernel d kind).comap
        (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
        (measurable_const.prodMk measurable_id)) ∘ₘ
          (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.snd ≪
      (volume : Measure ℝ) := by
  let κ : Kernel (PhasePoint d × PhasePoint d) ((PhasePoint d × PhasePoint d) × ℝ) :=
    (definition73PhaseTimeRegularContactKernel d kind).comap
      (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
      (measurable_const.prodMk measurable_id)
  change (κ ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.snd ≪ volume
  apply Measure.AbsolutelyContinuous.mk
  intro I hI hnull
  have fiber (z : PhasePoint d × PhasePoint d) :
      κ z (Prod.snd ⁻¹' I) =
        definition73RegularContactKernel d kind (epsilon, z) (Prod.fst ⁻¹' I) := by
    change definition73PhaseTimeRegularContactKernel d kind (epsilon, z)
      (Prod.snd ⁻¹' I) = _
    rw [definition73PhaseTimeRegularContactKernel_apply]
    exact Measure.map_apply (definition73LocalTimePhaseSwap d).measurable
      (measurable_snd hI)
  rw [Measure.map_apply measurable_snd hI,
    Measure.bind_apply (measurable_snd hI) κ.aemeasurable]
  calc
    _ = ∫⁻ z : PhasePoint d × PhasePoint d,
        definition73RegularContactKernel d kind (epsilon, z) (Prod.fst ⁻¹' I) :=
      lintegral_congr fiber
    _ = 0 := lintegral_definition73RegularContactKernel_time_null hd he kind hI hnull

/-- Two actual local contact laws, each integrated in its own ordinary
incoming pair-phase volume, have zero equal-time mass under their PRODUCT.
This is not an independence assertion about an actual history measure. -/
theorem definition73PhaseTimeRegularContactKernel_prod_time_diagonal_null
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (first second : AtomKind) :
    let law := fun kind : AtomKind ↦
      ((definition73PhaseTimeRegularContactKernel d kind).comap
        (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
        (measurable_const.prodMk measurable_id)) ∘ₘ
          (volume : Measure (PhasePoint d × PhasePoint d))
    (law first).prod (law second) {outputs | outputs.1.2 = outputs.2.2} = 0 := by
  let law := fun kind : AtomKind ↦
    ((definition73PhaseTimeRegularContactKernel d kind).comap
      (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
      (measurable_const.prodMk measurable_id)) ∘ₘ
        (volume : Measure (PhasePoint d × PhasePoint d))
  change (law first).prod (law second) {outputs | outputs.1.2 = outputs.2.2} = 0
  have htime : (law second).map Prod.snd ≪ (volume : Measure ℝ) :=
    definition73PhaseTimeRegularContactKernel_time_absolutelyContinuous_volume hd he second
  apply Measure.measure_prod_null_of_ae_null
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd))
  apply Filter.Eventually.of_forall
  intro output
  have singleton : (law second).map Prod.snd {output.2} = 0 :=
    htime (measure_singleton output.2)
  rw [Measure.map_apply measurable_snd (measurableSet_singleton output.2)] at singleton
  have section_eq : (Prod.mk output ⁻¹'
      ({outputs | outputs.1.2 = outputs.2.2} :
        Set (((PhasePoint d × PhasePoint d) × ℝ) × ((PhasePoint d × PhasePoint d) × ℝ)))) =
      (Prod.snd ⁻¹' {output.2}) := by
    ext next
    change (output.2 = next.2) ↔ next.2 = output.2
    exact eq_comm
  change (law second) (Prod.mk output ⁻¹' {outputs | outputs.1.2 = outputs.2.2}) = 0
  rw [section_eq]
  exact singleton

end

end Boltzmann.Molecule
