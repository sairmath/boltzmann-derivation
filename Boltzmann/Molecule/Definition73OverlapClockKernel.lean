module

public import Boltzmann.Molecule.Definition73LocalPhaseTimeBridge
public import Boltzmann.Molecule.Definition73GrowingFuturePrefixDomination

/-!
# Independent original O clock law, with the actual radial Jacobian and flux

The measure is constructed from the ORIGINAL relative-input radial kernel
and exactly ONE incoming flux, before comparison with the genuine O source.
An O atom changes neither ordered phase; its original phase-time law is the
map of this clock law, retaining the SAME signed time. This is not time
Lebesgue measure, a normalized proxy, or a caller-supplied marginal.

All real radii and natural dimensions are allowed. The independently
constructed clock law will permit moving one O time integration through
an actual time-insensitive future, while retaining that time in the full
joint observable. No chronological window, endpoint or physical acceptance
event is removed here, and no global fixed-end Delta identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OverlapClockKernel

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}

private theorem measurable_clockWeight :
    Measurable (fun point : (ℝ × (PhasePoint d × PhasePoint d)) × ℝ =>
      definition73IncomingFlux point.1.1 (point.2, point.1.2)) := by
  unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
  fun_prop

/-- Independently assembled original radial-time law weighted by one flux. -/
def overlapClockKernel (d : ℕ) :
    Kernel (ℝ × (PhasePoint d × PhasePoint d)) ℝ := by
  letI := isSFiniteKernel_definition73RadialTimeKernel d
  exact ((definition73RadialTimeKernel d).comap
    (fun input : ℝ × (PhasePoint d × PhasePoint d) =>
      ((input.2.1.1 - input.2.2.1, input.2.1.2 - input.2.2.2), input.1))
    (by fun_prop)).withDensity
      (fun input time => definition73IncomingFlux input.1 (time, input.2))

/-- This exact fiber retains the original singular radial-time measure,
not a selected time or replacement density against ordinary time volume. -/
theorem overlapClockKernel_apply (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    overlapClockKernel d (epsilon, incoming) =
      (definition73RadialTimeMeasure (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2) epsilon).withDensity
          (fun time => definition73IncomingFlux epsilon (time, incoming)) := by
  letI := isSFiniteKernel_definition73RadialTimeKernel d
  unfold overlapClockKernel
  rw [Kernel.withDensity_apply _ measurable_clockWeight, Kernel.comap_apply]
  rfl

/-- S-finiteness is proved from the original kernel and finite flux. -/
theorem isSFiniteKernel_overlapClockKernel (d : ℕ) :
    IsSFiniteKernel (overlapClockKernel d) := by
  letI := isSFiniteKernel_definition73RadialTimeKernel d
  unfold overlapClockKernel
  exact Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

/-- The same complete signed-time test carries the original flux once. -/
theorem lintegral_overlapClockKernel (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) {Q : ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ time, Q time ∂overlapClockKernel d (epsilon, incoming)) =
      ∫⁻ time, definition73IncomingFlux epsilon (time, incoming) * Q time
        ∂definition73RadialTimeMeasure (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) epsilon := by
  rw [overlapClockKernel_apply]
  have hflux : Measurable (fun time : ℝ =>
      definition73IncomingFlux epsilon (time, incoming)) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact lintegral_withDensity_eq_lintegral_mul _ hflux hQ

/-- The EXISTING O phase-time source is exactly the independent clock law
with the unchanged ORIGINAL ordered pair attached. No desired law is assumed. -/
theorem phaseTimeRegularOverlap_eq_map_clock (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    definition73PhaseTimeRegularContactKernel d .O (epsilon, incoming) =
      (overlapClockKernel d (epsilon, incoming)).map (fun time => (incoming, time)) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hattached : Measurable (fun time : ℝ => (incoming, time)) :=
    measurable_const.prodMk measurable_id
  have htest : Measurable (fun time : ℝ => Q (incoming, time)) := hQ.comp hattached
  rw [lintegral_definition73PhaseTimeRegularContactKernel_eq_iterated .O epsilon incoming hQ,
    lintegral_map hQ hattached,
    lintegral_overlapClockKernel epsilon incoming htest]
  apply lintegral_congr
  intro time
  rw [lintegral_definition73FluxVectorKernel]
  rfl

/-- The actual clock mass is at most one, including its ZERO branch.
This bound is not an assertion that every fiber is a probability measure. -/
theorem overlapClockKernel_mass_le_one (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    overlapClockKernel d (epsilon, incoming) Set.univ ≤ 1 := by
  have h := definition73PhaseTimeRegularContactKernel_apply_univ_le_one .O epsilon incoming
  have hattached : Measurable (fun time : ℝ => (incoming, time)) :=
    measurable_const.prodMk measurable_id
  rw [phaseTimeRegularOverlap_eq_map_clock, Measure.map_apply hattached MeasurableSet.univ] at h
  exact h

/-- Finite actual clock fibers justify finite selected-atom clock products;
their masses are not normalized. -/
theorem isFiniteMeasure_overlapClockKernel (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    IsFiniteMeasure (overlapClockKernel d (epsilon, incoming)) :=
  ⟨(overlapClockKernel_mass_le_one epsilon incoming).trans_lt (by simp)⟩

end

end Boltzmann.Molecule.OverlapClockKernel
