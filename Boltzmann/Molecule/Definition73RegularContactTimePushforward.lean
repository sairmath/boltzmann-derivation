module

public import Boltzmann.Molecule.Definition73RegularContactKernel

/-!
# Definition 7.3: the actual regular-contact time pushforward

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the local contact calculation in Proposition 7.5, printed page 66.

The existing regular-contact kernel is exactly the pushforward of the
actual flux-weighted radial-time measure by its literal time and ordered
C/O serial-output map. At a strict incoming contact, both measures reduce
to the same actual contact Dirac. If no such contact exists, both are zero.
The proof makes this exhaustive split internally; no selected event time
or desired measure identity is supplied as a premise.

All natural dimensions, real radii, and incoming phase pairs are retained.
No positivity, s-finiteness, Markov or physical grazing-null premise is
added. The result identifies this existing restricted local kernel only;
it does not construct the global associated Delta distribution or prove
the physical-indicator recursion or complete Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem measurable_regularContactTimeOutput {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    Measurable (fun t : ℝ ↦ (t, definition73SerialOutput kind epsilon (t, z))) :=
  measurable_id.prodMk
    ((continuous_definition73SerialOutput kind epsilon).measurable.comp
      (measurable_id.prodMk measurable_const))

/-- Exact unconditional fiber bridge for the existing regular-contact
kernel. Its two outgoing phases retain the original C/O serial order. -/
theorem definition73RegularContactKernel_eq_radialTimeFlux_pushforward
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    definition73RegularContactKernel d kind (epsilon, z) =
      ((definition73RadialTimeMeasure (z.1.1 - z.2.1) (z.1.2 - z.2.2) epsilon).withDensity
        (definition73RadialFlux (z.1.1 - z.2.1) (z.1.2 - z.2.2))).map
          (fun t : ℝ ↦ (t, definition73SerialOutput kind epsilon (t, z))) := by
  by_cases hcontact : ∃ t ∈ definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨t, ht, hc⟩ := hcontact
    rw [definition73RegularContactKernel_eq_dirac kind z ht hc,
      definition73RadialTimeMeasure_withFlux ht hc,
      Measure.map_dirac' (measurable_regularContactTimeOutput kind epsilon z)]
  · rw [definition73RegularContactKernel_eq_zero kind epsilon z hcontact,
      definition73RadialTimeMeasure_eq_zero _ _ _ hcontact]
    simp

/-- A measurable nonnegative regular-contact observable is the literal
ordered serial-output observable integrated against the actual radial-time
measure with its genuine incoming radial flux, including infinite tests. -/
theorem lintegral_definition73RegularContactKernel_radialTimeFlux
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (z : PhasePoint d × PhasePoint d)
    {Q : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ output, Q output ∂definition73RegularContactKernel d kind (epsilon, z) =
      ∫⁻ t, definition73RadialFlux (z.1.1 - z.2.1) (z.1.2 - z.2.2) t *
        Q (t, definition73SerialOutput kind epsilon (t, z))
        ∂definition73RadialTimeMeasure (z.1.1 - z.2.1) (z.1.2 - z.2.2) epsilon := by
  have houtput := measurable_regularContactTimeOutput kind epsilon z
  have hflux : Measurable
      (definition73RadialFlux (z.1.1 - z.2.1) (z.1.2 - z.2.2)) := by
    unfold definition73RadialFlux
    fun_prop
  rw [definition73RegularContactKernel_eq_radialTimeFlux_pushforward kind epsilon z,
    lintegral_map hQ houtput]
  exact lintegral_withDensity_eq_lintegral_mul _ hflux
    (show Measurable (fun t : ℝ ↦ Q (t, definition73SerialOutput kind epsilon (t, z))) from
      hQ.comp houtput)

end

end Boltzmann.Molecule
