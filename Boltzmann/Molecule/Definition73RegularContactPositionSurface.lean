module

public import Boltzmann.Molecule.Definition73FluxWeightedDisintegration
public import Boltzmann.Molecule.Definition73RegularContactTimePushforward

/-!
# Definition 7.3: actual regular-contact kernel in position/surface coordinates

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and Proposition 7.5's local calculation (7.15), printed page 66.
Fix both velocities and the second incoming zero-time position. Integrating
the existing regular C/O kernel over the first incoming position equals
ordinary time and contact-surface integration with the printed incoming flux.

The change from original first position to relative position is an actual
volume-preserving translation. The first position is retained both in the
observable and in the literal ordered C/O serial-output input. Its value
on the surface is r - t*(v1-v2) + b, not the actual event-time position.
The output carrier remains time times the ordered outgoing phase pair.

Arbitrary measurable time windows and jointly measurable nonnegative tests
are retained, including infinite integrals and equal velocities. No boundary
or grazing set is discarded, and no further flux or sphere normalization is
introduced. This identifies the existing regular local kernel only, not the
global associated Delta product or the physical-indicator recursion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Exact surface representation of the actual regular local kernel after
integration over the original first incoming position. Both occurrences of
that position and the literal output-time window are preserved. -/
theorem setLIntegral_definition73RegularContactKernel_position_surface
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (b v₁ v₂ : Velocity d) {I : Set ℝ} (hI : MeasurableSet I)
    {Q : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ x₁, ∫⁻ output in Prod.fst ⁻¹' I, Q (x₁, output)
        ∂definition73RegularContactKernel d kind (epsilon, ((x₁, v₁), (b, v₂))) =
      ∫⁻ t in I, ∫⁻ r, ENNReal.ofReal (-min (⟪v₁ - v₂, r⟫_ℝ / epsilon) 0) *
        Q (r - t • (v₁ - v₂) + b,
          (t, definition73SerialOutput kind epsilon
            (t, ((r - t • (v₁ - v₂) + b, v₁), (b, v₂)))))
        ∂definition73RadialContactMeasure d epsilon := by
  let z : Velocity d → PhasePoint d × PhasePoint d :=
    fun x₁ ↦ ((x₁, v₁), (b, v₂))
  let F : Velocity d × ℝ → ℝ≥0∞ := fun p ↦
    Q (p.1 + b, (p.2, definition73SerialOutput kind epsilon (p.2, z (p.1 + b))))
  have hz : Measurable z := by
    dsimp only [z]
    fun_prop
  have hserial : Measurable (fun p : Velocity d × ℝ ↦
      definition73SerialOutput kind epsilon (p.2, z (p.1 + b))) :=
    (continuous_definition73SerialOutput kind epsilon).measurable.comp
      (measurable_snd.prodMk (hz.comp (measurable_fst.add_const b)))
  have hF : Measurable F :=
    hQ.comp ((measurable_fst.add_const b).prodMk (measurable_snd.prodMk hserial))
  have hdomain : MeasurableSet
      (Prod.fst ⁻¹' I : Set (ℝ × (PhasePoint d × PhasePoint d))) := measurable_fst hI
  calc
    _ = ∫⁻ x, ∫⁻ output in Prod.fst ⁻¹' I, Q (x + b, output)
        ∂definition73RegularContactKernel d kind (epsilon, z (x + b)) :=
      ((measurePreserving_add_right (volume : Measure (Velocity d)) b).lintegral_comp_emb
        (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding
        (fun x₁ : Velocity d ↦ ∫⁻ output in Prod.fst ⁻¹' I, Q (x₁, output)
          ∂definition73RegularContactKernel d kind (epsilon, z x₁))).symm
    _ = ∫⁻ x, ∫⁻ t in I, F (x, t)
        ∂(definition73RadialTimeMeasure x (v₁ - v₂) epsilon).withDensity
          (definition73RadialFlux x (v₁ - v₂)) := by
      apply lintegral_congr
      intro x
      have hQx : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) ↦
          Q (x + b, output)) := hQ.comp measurable_prodMk_left
      have houtput : Measurable (fun t : ℝ ↦
          (t, definition73SerialOutput kind epsilon (t, z (x + b)))) :=
        measurable_id.prodMk
          ((continuous_definition73SerialOutput kind epsilon).measurable.comp
            (measurable_id.prodMk measurable_const))
      rw [definition73RegularContactKernel_eq_radialTimeFlux_pushforward kind epsilon
        (z (x + b)), setLIntegral_map hdomain hQx houtput]
      change (∫⁻ t in I,
        Q (x + b, (t, definition73SerialOutput kind epsilon (t, z (x + b))))
        ∂(definition73RadialTimeMeasure ((x + b) - b) (v₁ - v₂) epsilon).withDensity
          (definition73RadialFlux ((x + b) - b) (v₁ - v₂))) = _
      simp only [add_sub_cancel_right]
      rfl
    _ = _ := by
      simpa only [F, z] using
        setLIntegral_definition73RadialIncomingDisintegration_withFlux hd he (v₁ - v₂) hI hF

/-- All real times give the corresponding unrestricted local surface
formula, with the same original-position and ordered-output dependence. -/
theorem lintegral_definition73RegularContactKernel_position_surface
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (b v₁ v₂ : Velocity d)
    {Q : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ x₁, ∫⁻ output, Q (x₁, output)
        ∂definition73RegularContactKernel d kind (epsilon, ((x₁, v₁), (b, v₂))) =
      ∫⁻ t, ∫⁻ r, ENNReal.ofReal (-min (⟪v₁ - v₂, r⟫_ℝ / epsilon) 0) *
        Q (r - t • (v₁ - v₂) + b,
          (t, definition73SerialOutput kind epsilon
            (t, ((r - t • (v₁ - v₂) + b, v₁), (b, v₂)))))
        ∂definition73RadialContactMeasure d epsilon := by
  simpa only [Set.preimage_univ, Measure.restrict_univ] using
    setLIntegral_definition73RegularContactKernel_position_surface
      hd he kind b v₁ v₂ (I := Set.univ) MeasurableSet.univ hQ

end

end Boltzmann.Molecule
