module

public import Boltzmann.Molecule.AssociatedReductionVirtualPhases
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The exact clock origin of associated-reduction phases and times

Locked source: arXiv:2408.07818v3, Definition 3.8, equation (3.10),
Remark 3.24, and the atom-layer time bands in Definition 7.3 and Proposition 7.5.

An associated reduction uses its existing local trajectory clock, whose
layer `ellLo` starts at zero. The absolute paper clock starts that same
layer at `c = (ellLo - 1) * tau`. Thus each event time is translated by `+c`,
and each local virtual phase is transported by `-c`. The existing free
transport group law proves that these two changes preserve every actual
phase reading, on the complete represented carrier and at incoming events.
The trajectory itself is always evaluated at its original LOCAL time.

The actual closed local event bands translate exactly to the literal closed
real layer bands. Strict parent ordering is preserved by the common shift.
No endpoint is removed and no strict layer-window membership is inferred.
Physical particles remain the exact particles of the represented pieces.

This simultaneous clock transport does not resolve the separate literal
minus-spatial-shift issue in equation (7.8), identify Q readings, remove an
InputSignIsolation premise, or claim a physical-indicator identity. It also
does not construct a globally shifted trajectory, relabel particles, or
identify the resulting coordinates with a complete Definition-7.3 domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}

/-- The real absolute-paper origin of the associated reduction's LOCAL
clock. The reduction parameter fixes the same data and positive width. -/
def realClockOrigin (_r : AssociatedTopologicalReduction data epsilon gamma tau) : ℝ :=
  ((data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)

variable (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- A represented edge's virtual phase relative to absolute paper time
zero: inverse free transport of its already constructed LOCAL phase. -/
def absoluteClockEdgePhase (edge : data.incidence.Edge) : PhasePoint d :=
  Kinetic.freeTransport (-r.realClockOrigin) (r.localClockEdgePhase edge)

/-- Each actual local event time translated to the absolute real paper
clock; atom identities and the reduction's event correspondence are kept. -/
def absoluteClockAtomTimes (atom : data.incidence.Atom) : ℝ :=
  (r.events.eventTime atom : ℝ) + r.realClockOrigin

/-- Simultaneously translating time forward and the virtual phase backward
preserves the free-transport reading at every real local time. -/
theorem freeTransport_absoluteClockEdgePhase (edge : data.incidence.Edge) (time : ℝ) :
    Kinetic.freeTransport (time + r.realClockOrigin) (r.absoluteClockEdgePhase edge) =
      Kinetic.freeTransport time (r.localClockEdgePhase edge) := by
  rw [absoluteClockEdgePhase, ← Kinetic.freeTransport_add, add_neg_cancel_right]

/-- Every actual represented-carrier reading is preserved by the explicit
clock change, while the trajectory remains evaluated at LOCAL `time`. -/
theorem eq_freeTransport_absoluteClockEdgePhase_of_mem
    (edge : data.incidence.Edge) {time : ℝ≥0}
    (htime : time ∈
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.times) :
    gamma time (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf edge)).1.particle =
      Kinetic.freeTransport ((time : ℝ) + r.realClockOrigin) (r.absoluteClockEdgePhase edge) := by
  rw [r.freeTransport_absoluteClockEdgePhase]
  exact r.eq_freeTransport_localClockEdgePhase_of_mem edge htime

/-- At an actual bottom incidence, the absolute atom time and absolute
virtual edge phase reproduce the actual incoming LOCAL path value. -/
theorem eq_freeTransport_absoluteClockEdgePhase_of_bottom_incidence
    {atom : data.incidence.Atom} {edge : data.incidence.Edge}
    (hincident : data.incidence.EdgeAtAtomOnSide atom .bottom edge) :
    gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
      Kinetic.freeTransport (r.absoluteClockAtomTimes atom) (r.absoluteClockEdgePhase edge) := by
  rw [absoluteClockAtomTimes, r.freeTransport_absoluteClockEdgePhase]
  exact r.eq_freeTransport_localClockEdgePhase_of_bottom_incidence hincident

/-- Translating the actual closed local band yields the literal closed
real atom-layer band, using the same width and the existing named endpoints.
Neither strict endpoint exclusion nor chronology beyond parent order is
asserted. -/
theorem absoluteClockAtomTimes_mem_closed_layerBand (atom : data.incidence.Atom) :
    r.absoluteClockAtomTimes atom ∈
      Set.Icc
        (definition75AtomLayerLowerTime data.layers (⟨tau, r.tau_pos⟩ : PositiveLayerWidth) atom)
        (definition75AtomLayerUpperTime data.layers (⟨tau, r.tau_pos⟩ : PositiveLayerWidth) atom) := by
  have hlocal := r.layer_time atom
  have hlower :
      (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) * (tau : ℝ) ≤
        (r.events.eventTime atom : ℝ) := by
    exact_mod_cast hlocal.1
  have hupper : (r.events.eventTime atom : ℝ) ≤
      ((((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) + 1 : ℕ) : ℝ) *
        (tau : ℝ) := by
    exact_mod_cast hlocal.2
  have hcast : (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) =
      ((data.layers.atomLayer atom).1 : ℝ) - (data.layers.bounds.ellLo : ℝ) :=
    Nat.cast_sub (AtomLayer.lower_le (data.layers.atomLayer atom))
  change definition75AtomLayerLowerTime data.layers ⟨tau, r.tau_pos⟩ atom ≤
      (r.events.eventTime atom : ℝ) + r.realClockOrigin ∧
    (r.events.eventTime atom : ℝ) + r.realClockOrigin ≤
      definition75AtomLayerUpperTime data.layers ⟨tau, r.tau_pos⟩ atom
  constructor
  · calc
      definition75AtomLayerLowerTime data.layers ⟨tau, r.tau_pos⟩ atom =
          (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) *
              (tau : ℝ) + r.realClockOrigin := by
        simp only [definition75AtomLayerLowerTime, realClockOrigin, hcast]
        ring
      _ ≤ (r.events.eventTime atom : ℝ) + r.realClockOrigin :=
        add_le_add hlower le_rfl
  · calc
      (r.events.eventTime atom : ℝ) + r.realClockOrigin ≤
          ((((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) + 1 : ℕ) : ℝ) *
              (tau : ℝ) + r.realClockOrigin := add_le_add hupper le_rfl
      _ = definition75AtomLayerUpperTime data.layers ⟨tau, r.tau_pos⟩ atom := by
        simp only [definition75AtomLayerUpperTime, realClockOrigin,
          Nat.cast_add, Nat.cast_one, hcast]
        ring

/-- A common change of clock origin preserves the actual strict
child-before-parent event order. -/
theorem absoluteClockAtomTimes_lt_of_parent
    {parent child : data.incidence.Atom}
    (hparent : data.incidence.Parent parent child) :
    r.absoluteClockAtomTimes child < r.absoluteClockAtomTimes parent := by
  have hlocal : (r.events.eventTime child : ℝ) < (r.events.eventTime parent : ℝ) := by
    exact_mod_cast r.parent_time_order hparent
  exact add_lt_add_of_lt_of_le hlocal le_rfl

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
