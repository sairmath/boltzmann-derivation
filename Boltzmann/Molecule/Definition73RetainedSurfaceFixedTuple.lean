module

public import Boltzmann.Molecule.Definition73RetainedTopLiveLineChart
public import Boltzmann.Molecule.Definition73TerminalSurfaceTopReadback

/-!
# Every retained surface parameter keeps the supplied original fixed tuple

The anchor and every spectator coordinate are extracted from the SAME
original fixed and remaining complementary tuple. The first actual owner
line is in the original complementary top carrier. Therefore the whole
surface top, reconstructed with its actual first phase, has exactly the
supplied fixed-top block, pointwise for every surface parameter.

For every such parameter the existing preceding backward-prefix kernel
is evaluated at the actual recovered full bottom-line configuration.
Its proved fiber readback and the exact terminal original-state decoder
then retain ALL supplied literal fixed-top phases almost everywhere under
that very prior fiber. No ambient-AE restriction, prescribed bottom density,
source identity, contact-sphere hypothesis or mass normalization is used.
Dimension and radius are arbitrary; neither positivity nor atom kind is
needed for these coordinate/readback assertions. Empty fixed, remaining
and spectator carriers, and a zero-length preceding history, are uniform.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedSurfaceFixedTuple

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor BackwardPrefixJoint RetainedFixedTopDisintegration
open NativeFixedTopComplementSplit
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule hpath presentations index
local notation "Remaining" => RemainingTopPhase d hpath owners.1

variable (hfirst :
  (hpath.lineEnds.topEndOf (actualBottomOwnerPair schedule presentations index).1).1 ∉
    M.fixedEndEdges)

include hfirst

local notation "anchor" => RetainedTopLiveLineChart.anchor hpath owners.1 owners.2 hfirst
local notation "spectators" =>
  RetainedTopLiveLineChart.spectators hpath owners.1 owners.2 hfirst
local notation "surface" =>
  FixedTopLiveLineSurface.surfaceLiveDecoder owners.1 owners.2 distinct

/-- The FULL surface top is the actual live-line chart using the SAME
supplied fixed/remaining tuple and its OWN first phase. No spectator
alignment or equality on merely the active pair is assumed. -/
theorem surfaceTop_eq_topState (epsilon : ℝ) (fixed : FixedTopPhase d M)
    (remaining : Remaining) (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2 =
      FixedTopLiveLineSurface.topState owners.1 owners.2 distinct
        (anchor fixed remaining) (spectators fixed remaining)
        ((surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2
          owners.1) := by
  apply (definition73TwoLinePhaseMeasurableEquiv owners.1 owners.2 distinct).injective
  rw [definition73TwoLinePhaseMeasurableEquiv_apply,
    FixedTopLiveLineSurface.topState, MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact FixedTopLiveLineSurface.surfaceLiveDecoder_topSecond
        owners.1 owners.2 distinct epsilon (anchor fixed remaining)
          (spectators fixed remaining) parameters
  · funext line
    exact (FixedTopLiveLineSurface.surfaceLiveDecoder_spectator
      owners.1 owners.2 distinct epsilon (anchor fixed remaining)
        (spectators fixed remaining) parameters line).2

/-- Every literal original fixed phase equals the supplied fixed tuple
POINTWISE at every surface parameter, not only after integrating a law. -/
theorem surfaceTop_fixedTuple (epsilon : ℝ) (fixed : FixedTopPhase d M)
    (remaining : Remaining) (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (topSplit hpath
      (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2).1 =
        fixed := by
  have assembled :
      (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2 =
        assembleTop hpath owners.1 hfirst fixed
          ((surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2
            owners.1) remaining :=
    (surfaceTop_eq_topState schedule hpath presentations index hfirst
      epsilon fixed remaining parameters).trans
      (RetainedTopLiveLineChart.assembleTop_eq_topState hpath owners.1 owners.2
        hfirst distinct fixed _ remaining).symm
  rw [assembled, topSplit_assembleTop]

/-- At EVERY remaining tuple and EVERY independently supplied surface
parameter, the ACTUAL prior fiber retains the entire original fixed-top
tuple through the terminal raw-state decoder. Only the prior history is
almost everywhere, under its own kernel at the exact recovered full bottom. -/
theorem terminalSurfaceState_ae_suppliedFixedTuple
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ) (fixed : FixedTopPhase d M)
    (remaining : Remaining) (parameters : FixedTopContactSurface.SurfaceParameters d) :
    ∀ᵐ past ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
        (Nat.le_of_lt index.isLt)
        (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.1,
      fixedTopReader
          (TerminalFixedTopRawSurface.terminalSurfaceState schedule hpath presentations
            index last epsilon (anchor fixed remaining) (spectators fixed remaining)
              (parameters, past)) = fixed := by
  filter_upwards [TerminalSurfaceTopReadback.terminalSurfaceState_ae_fixedTop
    schedule hpath presentations index last epsilon (anchor fixed remaining)
      (spectators fixed remaining) parameters] with past hfixed
  exact hfixed.trans
    (surfaceTop_fixedTuple schedule hpath presentations index hfirst
      epsilon fixed remaining parameters)

end

end Boltzmann.Molecule.RetainedSurfaceFixedTuple
