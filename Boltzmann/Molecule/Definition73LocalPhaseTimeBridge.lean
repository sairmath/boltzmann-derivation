module

public import Boltzmann.Molecule.Definition73RegularContactKernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: explicit local phase--time carrier bridge

The regular-contact kernel is naturally constructed in the serial output
order `(time, outgoing phase pair)`, while the associated-variable carrier
records phase coordinates before its atom-time coordinates.  This file makes
that local representation change explicit by a measurable equivalence and
pushes every regular-contact fiber forward along it.  The inverse fiber
identity proves that no information is lost by the implementation order.

The bridge is deliberately local.  It neither inserts the two outgoing phases
into atom edge slots nor inserts the time into an atom-indexed time family.
Consequently it is not a global associated-variable carrier equivalence, not
the complete distribution `Delta_n`, and not equation (7.15).  Endpoint,
grazing, tie, and simultaneous-collision null sets also remain outside this
file.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Swap the local serial output order from `(time, phase pair)` to
`(phase pair, time)`.  This is only a representation equivalence; it does not
choose an event time or identify any atom edge/time slot. -/
def definition73LocalTimePhaseSwap (d : ℕ) :
    (ℝ × (PhasePoint d × PhasePoint d)) ≃ᵐ
      ((PhasePoint d × PhasePoint d) × ℝ) :=
  MeasurableEquiv.prodComm

@[simp]
theorem definition73LocalTimePhaseSwap_apply {d : ℕ}
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73LocalTimePhaseSwap d p = (p.2, p.1) := rfl

@[simp]
theorem definition73LocalTimePhaseSwap_symm_apply {d : ℕ}
    (p : (PhasePoint d × PhasePoint d) × ℝ) :
    (definition73LocalTimePhaseSwap d).symm p = (p.2, p.1) := rfl

/-- The local regular-contact kernel represented with phase output before
event time.  Its input remains the original `(epsilon, incoming phase pair)`;
only the output carrier is changed. -/
def definition73PhaseTimeRegularContactKernel (d : ℕ) (kind : AtomKind) :
    Kernel (ℝ × (PhasePoint d × PhasePoint d))
      ((PhasePoint d × PhasePoint d) × ℝ) :=
  (definition73RegularContactKernel d kind).map
    (definition73LocalTimePhaseSwap d)

/-- Forward fiber representation: the phase--time fiber is exactly the
pushforward of the serial time--phase fiber. -/
theorem definition73PhaseTimeRegularContactKernel_apply (d : ℕ) (kind : AtomKind)
    (input : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73PhaseTimeRegularContactKernel d kind input =
      (definition73RegularContactKernel d kind input).map
        (definition73LocalTimePhaseSwap d) := by
  rw [definition73PhaseTimeRegularContactKernel,
    Kernel.map_apply _ (definition73LocalTimePhaseSwap d).measurable]

/-- Inverse fiber representation: mapping a phase--time fiber back by the
inverse swap recovers the original regular-contact fiber exactly. -/
theorem definition73RegularContactKernel_eq_inverse_phaseTimeFiber
    (d : ℕ) (kind : AtomKind)
    (input : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73RegularContactKernel d kind input =
      (definition73PhaseTimeRegularContactKernel d kind input).map
        (definition73LocalTimePhaseSwap d).symm := by
  rw [definition73PhaseTimeRegularContactKernel_apply,
    MeasurableEquiv.map_symm_map]

/-- Nonnegative integration is transported exactly through the local carrier
swap.  Because the map is a measurable equivalence, no measurability premise
on the test is needed for this representation identity. -/
theorem lintegral_definition73PhaseTimeRegularContactKernel {d : ℕ}
    (kind : AtomKind) (input : ℝ × (PhasePoint d × PhasePoint d))
    (Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ p, Q p ∂definition73PhaseTimeRegularContactKernel d kind input =
      ∫⁻ p, Q (p.2, p.1) ∂definition73RegularContactKernel d kind input := by
  rw [definition73PhaseTimeRegularContactKernel_apply,
    MeasureTheory.lintegral_map_equiv Q (definition73LocalTimePhaseSwap d)]; rfl

/-- The phase--time fiber formula retains the actual radial-time measure and
the exact flux-vector kernel.  It is merely the existing local formula with
the two output factors exchanged. -/
theorem lintegral_definition73PhaseTimeRegularContactKernel_eq_iterated
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d)
    {Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ p, Q p ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, z) =
      ∫⁻ t, ∫⁻ q, Q (q, t) ∂definition73FluxVectorKernel kind epsilon (t, z)
        ∂definition73RadialTimeMeasure
          (z.1.1 - z.2.1) (z.1.2 - z.2.2) epsilon := by
  rw [lintegral_definition73PhaseTimeRegularContactKernel kind (epsilon, z) Q]
  have hQswap : Measurable
      (fun p : ℝ × (PhasePoint d × PhasePoint d) => Q (p.2, p.1)) := by
    fun_prop
  rw [lintegral_definition73RegularContactKernel kind epsilon z hQswap]

/-- S-finiteness is invariant under this measurable output representation
change.  No uniform inverse-flux estimate is introduced. -/
theorem isSFiniteKernel_definition73PhaseTimeRegularContactKernel
    (d : ℕ) (kind : AtomKind) :
    IsSFiniteKernel (definition73PhaseTimeRegularContactKernel d kind) := by
  letI : IsSFiniteKernel (definition73RegularContactKernel d kind) :=
    isSFiniteKernel_definition73RegularContactKernel d kind
  unfold definition73PhaseTimeRegularContactKernel
  infer_instance

/-- At a supplied actual strict incoming contact, the swapped fiber is the
Dirac mass at `(outgoing phase pair, time)`.  This does not select a collision
time or insert either coordinate into a global molecule carrier. -/
theorem definition73PhaseTimeRegularContactKernel_eq_dirac {d : ℕ}
    (kind : AtomKind) (z : PhasePoint d × PhasePoint d) {epsilon t : ℝ}
    (ht : t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hc : ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon) :
    definition73PhaseTimeRegularContactKernel d kind (epsilon, z) =
      Measure.dirac (definition73SerialOutput kind epsilon (t, z), t) := by
  rw [definition73PhaseTimeRegularContactKernel_apply,
    definition73RegularContactKernel_eq_dirac kind z ht hc,
    Measure.map_dirac' (definition73LocalTimePhaseSwap d).measurable]
  rfl

/-- The no-strict-incoming-contact zero branch is preserved by the output
carrier swap.  This is not a claim that every nonregular physical event is a
null event. -/
theorem definition73PhaseTimeRegularContactKernel_eq_zero {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (z : PhasePoint d × PhasePoint d)
    (hn : ¬∃ t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon) :
    definition73PhaseTimeRegularContactKernel d kind (epsilon, z) = 0 := by
  rw [definition73PhaseTimeRegularContactKernel_apply,
    definition73RegularContactKernel_eq_zero kind epsilon z hn,
    Measure.map_zero]

end

end Boltzmann.Molecule
