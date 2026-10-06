module

public import Boltzmann.Molecule.Definition73LocalPhaseTimeBridge
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3 / equation (7.15): local closed-window contact boundary

Equation (7.15) integrates one atom's four vector Dirac factors, radial
contact factor, incoming flux, and event time over the literal closed window

`[(ell[n] - 1) * tau, ell[n] * tau] ∩ [t_min, +infinity)`.

The existing regular-contact kernel already represents those local factors
on the strict incoming affine-contact branch.  This production module
specializes its fiber identity to that exact closed window, after the explicit
output-carrier swap from `(time, phase pair)` to `(phase pair, time)`.  A
supplied contact in the window evaluates an arbitrary nonnegative test at the
serial C/O output and at the same event time.  The event time is unique among
strict incoming affine contacts.

The local event below is deliberately not named `1_col` or its O-atom
analogue.  In the C case the paper's `1_col` indicates an actual physical
collision of two particles; the O case uses the analogous overlap event.
This repository currently has no edge-phase/particle-label/trajectory theorem
identifying either physical event with existence of the affine regular contact
below, nor a measurable physical event-time selector producing this `time`.
Those are the exact remaining bridges before this local theorem can be called
the full equation (7.15).  No open/closed endpoint replacement, global
molecule recursion, or Proposition 7.5 claim is made here.
-/

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The local strict-incoming affine-contact event inside the literal closed
time window printed in (7.15).  In the C case this is the target of the
missing physical `1_col` bridge, not a definition of that indicator; the
O case requires its analogous overlap-event bridge. -/
def definition715ClosedStrictIncomingContact
    {d : ℕ} {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom)
    (tMin epsilon : ℝ) (z : PhasePoint d × PhasePoint d) : Prop :=
  ∃ time,
    time ∈ definition75ClosedInductionTimeWindow layers tau atom tMin ∧
      time ∈ definition73IncomingTimes
        (z.1.1 - z.2.1) (z.1.2 - z.2.2) ∧
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon

theorem definition715ClosedStrictIncomingContact_iff
    {d : ℕ} {M : RawIncidence}
    {layers : LayerData M} {tau : PositiveLayerWidth} {atom : M.Atom}
    {tMin epsilon : ℝ} {z : PhasePoint d × PhasePoint d} :
    definition715ClosedStrictIncomingContact
        layers tau atom tMin epsilon z ↔
      ∃ time,
        time ∈ definition75ClosedInductionTimeWindow layers tau atom tMin ∧
          time ∈ definition73IncomingTimes
            (z.1.1 - z.2.1) (z.1.2 - z.2.2) ∧
          ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon :=
  Iff.rfl

/-- A radius has at most one contact time on the strict incoming branch of
the two affine incoming trajectories.  This proves the local uniqueness used
in (7.15), but does not select a physical collision time. -/
theorem definition715_strictIncomingContact_time_unique
    {d : ℕ} (z : PhasePoint d × PhasePoint d) {epsilon first second : ℝ}
    (hfirstIncoming : first ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hfirstContact :
      ‖z.1.1 - z.2.1 + first • (z.1.2 - z.2.2)‖ = epsilon)
    (hsecondIncoming : second ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hsecondContact :
      ‖z.1.1 - z.2.1 + second • (z.1.2 - z.2.2)‖ = epsilon) :
    first = second := by
  apply (strictAntiOn_definition73SeparationNorm
    (z.1.1 - z.2.1) (z.1.2 - z.2.2)).injOn
      hfirstIncoming hsecondIncoming
  exact hfirstContact.trans hsecondContact.symm

/-- The local event has a unique witness time.  The uniqueness is intrinsic
to strict incoming affine separation and is not an assumed choice. -/
theorem definition715ClosedStrictIncomingContact_existsUnique
    {d : ℕ} {M : RawIncidence}
    {layers : LayerData M} {tau : PositiveLayerWidth} {atom : M.Atom}
    {tMin epsilon : ℝ} {z : PhasePoint d × PhasePoint d}
    (hcontact : definition715ClosedStrictIncomingContact
      layers tau atom tMin epsilon z) :
    ∃! time,
      time ∈ definition75ClosedInductionTimeWindow layers tau atom tMin ∧
        time ∈ definition73IncomingTimes
          (z.1.1 - z.2.1) (z.1.2 - z.2.2) ∧
        ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon := by
  rcases hcontact with ⟨time, hwindow, hincoming, hradius⟩
  refine ⟨time, ⟨hwindow, hincoming, hradius⟩, ?_⟩
  intro other hother
  exact definition715_strictIncomingContact_time_unique z
    hother.2.1 hother.2.2 hincoming hradius

/-- Exact phase-before-time set integral for an arbitrary time set at a
supplied strict incoming contact.  It is the carrier-swapped counterpart of
`setLIntegral_definition73RegularContactKernel`. -/
theorem setLIntegral_definition73PhaseTimeRegularContactKernel
    {d : ℕ} (kind : AtomKind) (z : PhasePoint d × PhasePoint d)
    {epsilon time : ℝ}
    (hincoming : time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hcontact :
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon)
    (I : Set ℝ)
    (Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ output in Prod.snd ⁻¹' I,
        Q output
        ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, z) =
      I.indicator
        (fun eventTime ↦
          Q (definition73SerialOutput kind epsilon (eventTime, z),
            eventTime))
        time := by
  rw [definition73PhaseTimeRegularContactKernel_eq_dirac
      kind z hincoming hcontact,
    setLIntegral_dirac]
  by_cases htime : time ∈ I <;> simp [htime]

/-- Equation-(7.15)-shaped local identity with the literal closed induction
window.  The indicator is still membership of the supplied affine contact,
not the paper's as-yet-unidentified physical `1_col`. -/
theorem setLIntegral_definition75ClosedInductionTimeWindow_phaseTimeKernel
    {d : ℕ} {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom)
    (tMin : ℝ) (kind : AtomKind) (z : PhasePoint d × PhasePoint d)
    {epsilon time : ℝ}
    (hincoming : time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hcontact :
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon)
    (Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ output in Prod.snd ⁻¹'
          definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output
        ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, z) =
      (definition75ClosedInductionTimeWindow layers tau atom tMin).indicator
        (fun eventTime ↦
          Q (definition73SerialOutput kind epsilon (eventTime, z),
            eventTime))
        time := by
  exact setLIntegral_definition73PhaseTimeRegularContactKernel
    kind z hincoming hcontact
      (definition75ClosedInductionTimeWindow layers tau atom tMin) Q

/-- At a supplied actual regular contact in the printed closed window, the
local integral evaluates `Q` at the exact serial C/O output and the same
event time, in `(phase pair, time)` order. -/
theorem definition715ClosedWindowLocalContactIdentity
    {d : ℕ} {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom)
    (tMin : ℝ) (kind : AtomKind) (z : PhasePoint d × PhasePoint d)
    {epsilon time : ℝ}
    (hwindow : time ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin)
    (hincoming : time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hcontact :
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon)
    (Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ output in Prod.snd ⁻¹'
          definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output
        ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, z) =
      Q (definition73SerialOutput kind epsilon (time, z), time) := by
  rw [setLIntegral_definition75ClosedInductionTimeWindow_phaseTimeKernel
      layers tau atom tMin kind z hincoming hcontact,
    Set.indicator_of_mem hwindow]

/-- If no strict incoming affine contact lies in the printed closed window,
the restricted local regular-contact fiber evaluates every nonnegative test
to zero.  This closes the complementary local branch without defining a
physical collision indicator. -/
theorem definition715ClosedWindowLocalContactIntegral_eq_zero_of_no_contact
    {d : ℕ} {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom)
    (tMin : ℝ) (kind : AtomKind) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d)
    (hnoContact : ¬definition715ClosedStrictIncomingContact
      layers tau atom tMin epsilon z)
    (Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ output in Prod.snd ⁻¹'
          definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output
        ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, z) = 0 := by
  by_cases hglobal : ∃ time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · rcases hglobal with ⟨time, hincoming, hcontact⟩
    rw [setLIntegral_definition75ClosedInductionTimeWindow_phaseTimeKernel
        layers tau atom tMin kind z hincoming hcontact]
    have hnotWindow : time ∉
        definition75ClosedInductionTimeWindow layers tau atom tMin := by
      intro hwindow
      exact hnoContact ⟨time, hwindow, hincoming, hcontact⟩
    exact Set.indicator_of_notMem hnotWindow _
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero
      kind epsilon z hglobal]
    simp

end

end Boltzmann.Molecule
