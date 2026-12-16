module

public import Boltzmann.Molecule.Definition73NativeFixedTopComplementSplit
public import Boltzmann.Molecule.Definition73FixedTopLiveLineSurface

/-!
# The retained fixed-top chart is the actual two-line live chart

Only one original complementary top phase varies. Every other original
line phase is independent of that variable, by the exact fixed/complement
assembly formula. Read the second phase and all literal spectator phases
from the SAME assembled configuration at first phase zero; the independence
proof makes these readers valid at every first phase, without changing any
fixed coordinate or remaining complementary coordinate.

The full original-line configuration is then exactly the existing Definition73FixedTopLiveLineSurface
two-line topState. This is a coordinate equality, not an identity merely
on contact support and not a substituted source marginal. All dimensions
and empty remaining/spectator carriers are included. There is no volume,
contact, clock, Markov, source reconstruction or conditional-density claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedTopLiveLineChart

open Classical MeasureTheory
open RetainedFixedTopDisintegration NativeFixedTopComplementSplit

noncomputable section

variable {M : RawIncidence} {d : ℕ}

variable (hpath : M.LinePathWellFormed) (first second : M.Line)
  (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)

local notation "Remaining" => RemainingTopPhase d hpath first
local notation "Rest" => FixedTopLiveLineSurface.Spectators d first second

/-- Changing only the chosen first phase leaves every OTHER literal
original line coordinate unchanged, whether fixed or complementary. -/
theorem assembleTop_eq_of_ne_first (fixed : FixedTopPhase d M)
    (phase otherPhase : PhasePoint d) (remaining : Remaining)
    (line : M.Line) (hne : line ≠ first) :
    assembleTop hpath first hfirst fixed phase remaining line =
      assembleTop hpath first hfirst fixed otherPhase remaining line := by
  by_cases hfixed : (hpath.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges
  · simp only [assembleTop_apply, dite_eq_left hfixed]
  · simp only [assembleTop_apply, dite_eq_right hfixed, dite_eq_right hne]

/-- The second original line phase, read from the SAME assembled fixed and
remaining parameters. Its independence of the zero first phase is proved. -/
def anchor (fixed : FixedTopPhase d M) (remaining : Remaining) : PhasePoint d :=
  assembleTop hpath first hfirst fixed 0 remaining second

/-- ALL actual spectator-line phases, with their literal original labels.
No spectator coordinate is synthesized, erased or independently sampled. -/
def spectators (fixed : FixedTopPhase d M) (remaining : Remaining) : Rest :=
  fun line => assembleTop hpath first hfirst fixed 0 remaining line.1

theorem measurable_anchor (fixed : FixedTopPhase d M) :
    Measurable (anchor hpath first second hfirst fixed) := by
  change Measurable (fun remaining : Remaining =>
    assembleTop hpath first hfirst fixed 0 remaining second)
  by_cases hfixed : (hpath.lineEnds.topEndOf second).1 ∈ M.fixedEndEdges
  · simp_rw [assembleTop_apply, dite_eq_left hfixed]
    exact measurable_const
  · by_cases same : second = first
    · simp_rw [assembleTop_apply, dite_eq_right hfixed, dite_eq_left same]
      exact measurable_const
    · simp_rw [assembleTop_apply, dite_eq_right hfixed, dite_eq_right same]
      exact measurable_pi_apply (⟨second, hfixed, same⟩ : RemainingTopLine hpath first)

theorem measurable_spectators (fixed : FixedTopPhase d M) :
    Measurable (spectators hpath first second hfirst fixed) := by
  apply Measurable.of_eval
  intro line
  change Measurable (fun remaining : Remaining =>
    assembleTop hpath first hfirst fixed 0 remaining line.1)
  have hne : line.1 ≠ first := fun same => line.2 (Or.inl same)
  by_cases hfixed : (hpath.lineEnds.topEndOf line.1).1 ∈ M.fixedEndEdges
  · simp_rw [assembleTop_apply, dite_eq_left hfixed]
    exact measurable_const
  · simp_rw [assembleTop_apply, dite_eq_right hfixed, dite_eq_right hne]
    exact measurable_pi_apply (⟨line.1, hfixed, hne⟩ : RemainingTopLine hpath first)

/-- The same anchor is read at EVERY chosen first phase. -/
theorem assembleTop_second_eq_anchor (distinct : first ≠ second)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d) (remaining : Remaining) :
    assembleTop hpath first hfirst fixed phase remaining second =
      anchor hpath first second hfirst fixed remaining :=
  assembleTop_eq_of_ne_first hpath first hfirst fixed phase 0 remaining second distinct.symm

/-- The same entire spectator tuple is read at EVERY chosen first phase,
including the vacuous empty spectator carrier. -/
theorem assembleTop_spectators_eq (fixed : FixedTopPhase d M)
    (phase : PhasePoint d) (remaining : Remaining) :
    (fun line : {line : M.Line // ¬ (line = first ∨ line = second)} =>
      assembleTop hpath first hfirst fixed phase remaining line.1) =
        spectators hpath first second hfirst fixed remaining := by
  funext line
  exact assembleTop_eq_of_ne_first hpath first hfirst fixed phase 0 remaining line.1
    (fun same => line.2 (Or.inl same))

/-- If the actual second top end is fixed, its anchor is precisely the
supplied value at that original fixed edge, for EVERY remaining tuple. -/
theorem anchor_eq_fixed
    (hsecond : (hpath.lineEnds.topEndOf second).1 ∈ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (remaining : Remaining) :
    anchor hpath first second hfirst fixed remaining =
      fixed ⟨hpath.lineEnds.topEndOf second, hsecond⟩ := by
  simp only [anchor, assembleTop_apply, dite_eq_left hsecond]

/-- Otherwise the anchor is the SAME original second coordinate in the
remaining complementary tuple, not an independently chosen parameter. -/
theorem anchor_eq_remaining (distinct : first ≠ second)
    (hsecond : (hpath.lineEnds.topEndOf second).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (remaining : Remaining) :
    anchor hpath first second hfirst fixed remaining =
      remaining ⟨second, hsecond, distinct.symm⟩ := by
  simp only [anchor, assembleTop_apply, dite_eq_right hsecond, dite_eq_right distinct.symm]

/-- Exact full original-line chart equality, not merely equality of an
active pair or an agreement of outputs after integrating the spectators. -/
theorem assembleTop_eq_topState (distinct : first ≠ second)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d) (remaining : Remaining) :
    assembleTop hpath first hfirst fixed phase remaining =
      FixedTopLiveLineSurface.topState first second distinct
        (anchor hpath first second hfirst fixed remaining)
        (spectators hpath first second hfirst fixed remaining) phase := by
  apply (definition73TwoLinePhaseMeasurableEquiv first second distinct).injective
  rw [definition73TwoLinePhaseMeasurableEquiv_apply,
    FixedTopLiveLineSurface.topState, MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · exact Prod.ext (assembleTop_first hpath first hfirst fixed phase remaining)
      (assembleTop_second_eq_anchor hpath first second hfirst distinct fixed phase remaining)
  · exact assembleTop_spectators_eq hpath first second hfirst fixed phase remaining

/-- Joint measurability in the varying first phase and every remaining
coordinate follows from the SAME exact original assembly map. -/
theorem measurable_topState_remaining_phase (distinct : first ≠ second)
    (fixed : FixedTopPhase d M) :
    Measurable (fun pair : PhasePoint d × Remaining =>
      FixedTopLiveLineSurface.topState first second distinct
        (anchor hpath first second hfirst fixed pair.2)
        (spectators hpath first second hfirst fixed pair.2) pair.1) := by
  have same : (fun pair : PhasePoint d × Remaining =>
      FixedTopLiveLineSurface.topState first second distinct
        (anchor hpath first second hfirst fixed pair.2)
        (spectators hpath first second hfirst fixed pair.2) pair.1) =
      (fun pair : PhasePoint d × Remaining =>
        assembleTop hpath first hfirst fixed pair.1 pair.2) := by
    funext pair
    exact (assembleTop_eq_topState hpath first second hfirst distinct fixed pair.1 pair.2).symm
  rw [same]
  exact measurable_assembleTop hpath first hfirst fixed

/-- Every literal original fixed coordinate stays pointwise equal to its
supplied parameter after passing to the actual live-line chart. -/
theorem topState_fixed (distinct : first ≠ second)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d) (remaining : Remaining)
    (edge : FixedTopEdge M) :
    FixedTopLiveLineSurface.topState first second distinct
      (anchor hpath first second hfirst fixed remaining)
      (spectators hpath first second hfirst fixed remaining) phase
        (M.lineOfEdge edge.1.1) = fixed edge := by
  rw [← assembleTop_eq_topState hpath first second hfirst distinct fixed phase remaining]
  exact assembleTop_fixed hpath first hfirst fixed phase remaining edge

/-- Each remaining complementary original line also keeps its OWN phase,
including the second line when it belongs to that literal remaining set. -/
theorem topState_remaining (distinct : first ≠ second)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d) (remaining : Remaining)
    (line : RemainingTopLine hpath first) :
    FixedTopLiveLineSurface.topState first second distinct
      (anchor hpath first second hfirst fixed remaining)
      (spectators hpath first second hfirst fixed remaining) phase line.1 =
        remaining line := by
  rw [← assembleTop_eq_topState hpath first second hfirst distinct fixed phase remaining]
  exact assembleTop_remaining hpath first hfirst fixed phase remaining line

end

end Boltzmann.Molecule.RetainedTopLiveLineChart
