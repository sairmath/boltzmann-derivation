module

public import Boltzmann.Molecule.Definition73PrintedVectorResidual
public import Boltzmann.Molecule.Definition73RadialContactMeasure

/-!
# Literal local vector-residual and separation-radius coordinates

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the local coordinate integrations in Proposition 7.5, printed page 66.
The output phase pair and time are sent to the exact four printed vector
residuals and the actual incoming separation radius. The phase-before-time
carrier is retained, with radius occupying the final real coordinate.

For fixed incoming phases, the map is injective on the exact strict incoming
time preimage: equality of radii determines time by strict radial monotonicity,
then the printed vector residuals determine the outgoing phases. Its genuine
restriction to that measurable stratum is a measurable embedding. Zero relative
velocity, empty strict domains, every real diameter and every dimension are
included, with no chosen contact time or unit-normal assumption.

No volume-preserving assertion is made for this radius coordinate. Its radial
Jacobian, any global triangular determinant, grazing or endpoint null sets,
and the global associated Delta product remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

/-- The exact ordered vector residuals together with the actual separation
radius, not a radius residual and not a substitute outgoing-phase difference. -/
def definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (output : (PhasePoint d × PhasePoint d) × ℝ) :
    (PhasePoint d × PhasePoint d) × ℝ :=
  (definition73PrintedVectorResidual kind epsilon (output.2, incoming) output.1,
    ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖)

/-- Joint continuity retains both incoming phases, both outgoing phases and
the real time as variables, for every fixed original kind and real diameter. -/
theorem continuous_definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) :
    Continuous (fun input : (PhasePoint d × PhasePoint d) ×
        ((PhasePoint d × PhasePoint d) × ℝ) ↦
      definition73PrintedPhaseRadiusCoordinates kind epsilon input.1 input.2) := by
  unfold definition73PrintedPhaseRadiusCoordinates
  apply Continuous.prodMk
  · have hinput : Continuous (fun input : (PhasePoint d × PhasePoint d) ×
        ((PhasePoint d × PhasePoint d) × ℝ) ↦ ((input.2.2, input.1), input.2.1)) := by
      fun_prop
    exact (continuous_definition73PrintedVectorResidual kind epsilon).comp hinput
  · fun_prop

/-- The actual local coordinate map is jointly measurable in all its input
and output variables at fixed kind and diameter. -/
theorem measurable_definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) :
    Measurable (fun input : (PhasePoint d × PhasePoint d) ×
        ((PhasePoint d × PhasePoint d) × ℝ) ↦
      definition73PrintedPhaseRadiusCoordinates kind epsilon input.1 input.2) :=
  (continuous_definition73PrintedPhaseRadiusCoordinates kind epsilon).measurable

/-- On precisely the strict incoming time preimage, the true radius first
recovers the time and the literal vector residual then recovers the phases. -/
theorem injOn_definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    Set.InjOn (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming)
      (Prod.snd ⁻¹' definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) := by
  intro first hfirst second hsecond h
  have hradius := congrArg Prod.snd h
  change ‖incoming.1.1 - incoming.2.1 + first.2 • (incoming.1.2 - incoming.2.2)‖ =
    ‖incoming.1.1 - incoming.2.1 + second.2 • (incoming.1.2 - incoming.2.2)‖ at hradius
  have htime : first.2 = second.2 :=
    (strictAntiOn_definition73SeparationNorm
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)).injOn
      hfirst hsecond hradius
  have hvector := congrArg Prod.fst h
  change definition73PrintedVectorResidual kind epsilon (first.2, incoming) first.1 =
    definition73PrintedVectorResidual kind epsilon (second.2, incoming) second.1 at hvector
  rw [htime] at hvector
  exact Prod.ext
    (injective_definition73PrintedVectorResidual kind epsilon (second.2, incoming) hvector)
    htime

/-- The actual restriction to the measurable strict incoming stratum is a
measurable embedding; no injectivity premise or totalized inverse is supplied. -/
theorem measurableEmbedding_definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    MeasurableEmbedding
      ((Prod.snd ⁻¹' definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) :
          Set ((PhasePoint d × PhasePoint d) × ℝ)).domRestrict
        (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming)) := by
  have hstratum : MeasurableSet
      (Prod.snd ⁻¹' definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) :
          Set ((PhasePoint d × PhasePoint d) × ℝ)) := by
    change MeasurableSet {output : (PhasePoint d × PhasePoint d) × ℝ |
      ⟪incoming.1.2 - incoming.2.2,
        incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)⟫_ℝ < 0}
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  apply ContinuousOn.measurableEmbedding hstratum
    (((continuous_definition73PrintedPhaseRadiusCoordinates kind epsilon).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
    (injOn_definition73PrintedPhaseRadiusCoordinates kind epsilon incoming)

/-- The zero-vector and prescribed-radius fiber is exactly the actual
serial-output graph together with the literal radial contact equation.
This equality itself does not impose the strict incoming restriction. -/
theorem definition73PrintedPhaseRadiusCoordinates_eq_zero_radius_iff {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (output : (PhasePoint d × PhasePoint d) × ℝ) :
    definition73PrintedPhaseRadiusCoordinates kind epsilon incoming output = (0, epsilon) ↔
      output.1 = definition73SerialOutput kind epsilon (output.2, incoming) ∧
        ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖ = epsilon := by
  rw [definition73PrintedPhaseRadiusCoordinates, Prod.mk.injEq,
    definition73PrintedVectorResidual_eq_zero_iff]

end

end Boltzmann.Molecule
