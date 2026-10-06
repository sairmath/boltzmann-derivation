module

public import Boltzmann.Molecule.Definition73TerminalFixedTopRawSurface
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# Every terminal surface parameter retains its whole original top

For EVERY supplied contact-surface parameter, the existing preceding
backward-prefix kernel is evaluated at the actual recovered full line
configuration. Its every-input live readback, followed by the original
two-owner append and the exact terminal raw-state chart, recovers the
COMPLETE original top configuration. This includes every spectator line,
not only the two appended owner coordinates.

The spectator assertion is almost everywhere under that actual preceding
kernel. It is not asserted for arbitrary earlier histories, and it is not
obtained by restricting an ambient-volume almost-everywhere law to the
singular surface. The surface parameter itself is arbitrary pointwise;
no positivity, contact-sphere membership, nonzero mass or Markov premise
is needed. Zero preceding length and empty spectator carriers are uniform.

The literal original fixed-top reader is consequently the fixed block of
the SAME full surface top. No fixed-end membership is inferred, no bottom
parameter is prescribed, and no complete cut/star identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalSurfaceTopReadback

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixReadback
open BackwardRawTopReadback RetainedFixedTopDisintegration
open TerminalFixedTopRawSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule hpath presentations index
local notation "Rest" => FixedTopLiveLineSurface.Spectators d owners.1 owners.2
local notation "surface" => FixedTopLiveLineSurface.surfaceLiveDecoder
  owners.1 owners.2 distinct

private theorem restore_surface_top (epsilon : ℝ) (anchor : PhasePoint d)
    (spectators : Rest) (parameters : FixedTopContactSurface.SurfaceParameters d) :
    restoreOwnerPair owners.1 owners.2
      (surface epsilon anchor spectators parameters).2.2
      (surface epsilon anchor spectators parameters).2.1 =
        (surface epsilon anchor spectators parameters).2.2 := by
  funext line
  by_cases hsecond : line = owners.2
  · subst line
    simp only [restoreOwnerPair, Function.update_self]
  · by_cases hfirst : line = owners.1
    · subst line
      simp only [restoreOwnerPair, Function.update_of_ne hsecond, Function.update_self]
    · simp only [restoreOwnerPair, Function.update_of_ne hsecond, Function.update_of_ne hfirst]
      have hspectator : ¬ (line = owners.1 ∨ line = owners.2) := by
        intro member
        exact member.elim hfirst hsecond
      have readback := FixedTopLiveLineSurface.surfaceLiveDecoder_spectator
        owners.1 owners.2 distinct epsilon anchor spectators parameters ⟨line, hspectator⟩
      exact readback.1.trans readback.2.symm

/-- At EACH parameter of the independently constructed surface, the REAL
preceding backward history retains the whole supplied surface top through
the original terminal chart. The quantifier over surface parameters is
pointwise; only the prior history is almost everywhere under its own fiber.
No arbitrary-history spectator alignment or ambient AE restriction is used. -/
theorem terminalSurfaceState_ae_originalTop
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    ∀ᵐ past ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
        (Nat.le_of_lt index.isLt) (surface epsilon anchor spectators parameters).2.1,
      originalTopReader hpath
          (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
            (parameters, past)) =
        (surface epsilon anchor spectators parameters).2.2 := by
  filter_upwards [backwardPrefixKernel_ae_live_readback schedule hpath presentations
    epsilon index.val (Nat.le_of_lt index.isLt)
      (surface epsilon anchor spectators parameters).2.1] with past hpast
  unfold terminalSurfaceState
  rw [terminalRawChart_originalTop]
  change schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
    (Nat.succ_le_of_lt index.isLt)
    (definition73GrowingHistoryAppend index.val
      (past, (actualTopOutputPair schedule presentations index
        (surface epsilon anchor spectators parameters).2.2,
        (surface epsilon anchor spectators parameters).1))) = _
  rw [RawIncidence.Definition73AtomLinearization.definition73GrowingLivePhaseReader_append]
  change restoreOwnerPair owners.1 owners.2
    (surface epsilon anchor spectators parameters).2.2
    (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
      (Nat.le_of_lt index.isLt) past) = _
  rw [hpast]
  exact restore_surface_top schedule hpath presentations index epsilon anchor spectators parameters

/-- ALL literal original fixed-top coordinates are read from the SAME
complete surface top, for every supplied surface parameter. This is a
consequence of the genuine prior-fiber theorem, not a new source law or
an assumption that any outgoing port belongs to the fixed-end carrier. -/
theorem terminalSurfaceState_ae_fixedTop
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    ∀ᵐ past ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
        (Nat.le_of_lt index.isLt) (surface epsilon anchor spectators parameters).2.1,
      fixedTopReader
          (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
            (parameters, past)) =
        (topSplit hpath (surface epsilon anchor spectators parameters).2.2).1 := by
  filter_upwards [terminalSurfaceState_ae_originalTop schedule hpath presentations index
    last epsilon anchor spectators parameters] with past htop
  rw [fixedTopReader_eq_split hpath, htop]

end

end Boltzmann.Molecule.TerminalSurfaceTopReadback
