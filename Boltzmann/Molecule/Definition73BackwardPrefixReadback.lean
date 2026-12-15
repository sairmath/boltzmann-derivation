module

public import Boltzmann.Molecule.Definition73BackwardPrefixJoint

/-!
# Every actual backward fiber reads back its supplied live configuration

The C560 backward prefix is an explicit finite recursion, not an arbitrarily
chosen disintegration modulo native-volume null sets. Consequently its live
readback can be proved at EVERY supplied top configuration, directly from
its actual fiber construction. Both reverse C and unchanged-clock O fibers
overwrite only the two actual owner lines. Writing the original top pair
back to those same owners restores the whole top configuration pointwise.

The successor draws the entire previous history at its recovered previous
live configuration. Its inductive readback holds at every such configuration,
then literal append writes the actual top pair while retaining all original
bottom phases, all earlier output pairs, and every stored signed time.
Genuine s-finite composition transports this statement to the successor.

No fiber conclusion is obtained by restricting a native-volume AE theorem.
No contact inverse, input normalization, positive radius/dimension, physical
acceptance or fixed-bottom conditioning is assumed. The derived live marginal
is a Dirac weighted by the ACTUAL backward-fiber mass, including zero and
infinite mass; it is not asserted to be a probability measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardPrefixReadback

open Classical MeasureTheory ProbabilityTheory
open LiveLineJointReversal BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Pair" => PhasePoint d × PhasePoint d

/-- Restore the two supplied original top coordinates, leaving every other
line exactly as it occurs in the supplied previous configuration. -/
def restoreOwnerPair (first second : M.Line) (top past : Lines) : Lines :=
  Function.update (Function.update past first (top first)) second (top second)

theorem measurable_restoreOwnerPair (first second : M.Line) (top : Lines) :
    Measurable (restoreOwnerPair first second top) := by
  unfold restoreOwnerPair
  fun_prop

/-- Exact restoration for EVERY overwritten pair. This is a coordinate
identity, with no collision or almost-everywhere premise. -/
theorem restoreOwnerPair_of_update (first second : M.Line) (top : Lines) (pair : Pair) :
    restoreOwnerPair first second top
      (Function.update (Function.update top first pair.1) second pair.2) = top := by
  funext line
  by_cases hs : line = second
  · subst line
    simp [restoreOwnerPair]
  · by_cases hf : line = first
    · subst line
      simp [restoreOwnerPair, hs]
    · simp [restoreOwnerPair, hs, hf]

/-- Every fiber of the actual forward live update leaves the complementary
original lines unchanged. Restoring its two owner coordinates recovers top,
without needing overlap support or any contact-mass hypothesis. -/
theorem ae_forwardLiveLineKernel_restore
    (first second : M.Line) (distinct : first ≠ second)
    (kind : AtomKind) (epsilon : ℝ) (top : Lines) :
    ∀ᵐ step ∂forwardLiveLineKernel first second distinct kind epsilon top,
      restoreOwnerPair first second top step.2 = top := by
  have hwrite : Measurable (fun output : ℝ × Pair =>
      (output.1, Function.update (Function.update top first output.2.1) second output.2.2)) := by
    fun_prop
  have hread : Measurable (fun step : ℝ × Lines =>
      restoreOwnerPair first second top step.2) :=
    (measurable_restoreOwnerPair first second top).comp measurable_snd
  rw [forwardLiveLineKernel_apply]
  apply (ae_map_iff hwrite.aemeasurable
    (measurableSet_eq_fun hread measurable_const)).mpr
  exact Filter.Eventually.of_forall (fun output =>
    restoreOwnerPair_of_update first second top output.2)

/-- The genuine reverse C fiber has the SAME spectator-preservation
property for every supplied top. It follows from its actual map/update
formula, not from any volume-integrated joint reversal statement. -/
theorem ae_reverseCollisionLiveLineKernel_restore
    (first second : M.Line) (distinct : first ≠ second)
    (epsilon : ℝ) (top : Lines) :
    ∀ᵐ step ∂reverseCollisionLiveLineKernel first second distinct epsilon top,
      restoreOwnerPair first second top step.2 = top := by
  have hwrite : Measurable (fun output : ℝ × Pair =>
      (output.1, Function.update (Function.update top first output.2.1) second output.2.2)) := by
    fun_prop
  have hread : Measurable (fun step : ℝ × Lines =>
      restoreOwnerPair first second top step.2) :=
    (measurable_restoreOwnerPair first second top).comp measurable_snd
  rw [reverseCollisionLiveLineKernel_apply]
  apply (ae_map_iff hwrite.aemeasurable
    (measurableSet_eq_fun hread measurable_const)).mpr
  exact Filter.Eventually.of_forall (fun output =>
    restoreOwnerPair_of_update first second top output.2)

/-- At the actual scheduled atom, reverse C and original-clock O both
change only their two actual original owner lines. -/
theorem ae_actualReverseLiveKernel_restore
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (top : Lines) :
    let owners := actualBottomOwnerPair schedule presentations index
    ∀ᵐ step ∂actualReverseLiveKernel schedule hpath presentations index epsilon top,
      restoreOwnerPair owners.1 owners.2 top step.2 = top := by
  dsimp only
  cases kindEq : M.atomKind (schedule.atomAt index) with
  | C =>
    rw [actualReverseLiveKernel_of_C schedule hpath presentations index epsilon kindEq]
    exact ae_reverseCollisionLiveLineKernel_restore _ _ _ epsilon top
  | O =>
    rw [actualReverseLiveKernel_of_O schedule hpath presentations index epsilon kindEq]
    exact ae_forwardLiveLineKernel_restore _ _ _ .O epsilon top

/-- If the previous kernel reads back EVERY supplied previous configuration,
the constructed successor reads back EVERY supplied current configuration.
Both composition factors are genuinely s-finite, and the entire previous
history is retained by the original append reader. -/
theorem backwardPrefixSuccessor_ae_live_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val))
    [IsSFiniteKernel previous]
    (previousReadback : ∀ past : Lines, ∀ᵐ history ∂previous past,
      schedule.definition73GrowingLivePhaseReader hpath presentations index.val
        (Nat.le_of_lt index.isLt) history = past)
    (top : Lines) :
    ∀ᵐ history ∂backwardPrefixSuccessor schedule hpath presentations index epsilon previous top,
      schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) history = top := by
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d)
    schedule hpath presentations index epsilon
  letI := isSFiniteKernel_predecessorHistoryKernel index previous
  have hnext := schedule.measurable_definition73GrowingLivePhaseReader
    (d := d) hpath presentations (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  have hreader : Measurable (fun pair : (ℝ × Lines) ×
      Definition73GrowingHistoryPrefix d M index.val =>
        appendFromBackwardStep schedule presentations index (top, pair)) :=
    (measurable_appendFromBackwardStep schedule presentations index).comp measurable_prodMk_left
  rw [backwardPrefixSuccessor_apply]
  apply (ae_map_iff hreader.aemeasurable
    (measurableSet_eq_fun hnext measurable_const)).mpr
  apply Kernel.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (hnext.comp hreader) measurable_const)
  filter_upwards [ae_actualReverseLiveKernel_restore
    schedule hpath presentations index epsilon top] with step hstep
  change ∀ᵐ history ∂previous step.2,
    schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
      (Nat.succ_le_of_lt index.isLt)
      (appendFromBackwardStep schedule presentations index (top, (step, history))) = top
  filter_upwards [previousReadback step.2] with history hhistory
  simp only [appendFromBackwardStep]
  rw [schedule.definition73GrowingLivePhaseReader_append]
  rw [hhistory]
  exact hstep

/-- The actually constructed finite backward recursion is supported on its
correct live fiber at EVERY supplied top, not merely at volume-almost every
top. All real radii and natural dimensions are retained, including zero
contact mass and empty atom/line cases allowed by the supplied bound. -/
theorem backwardPrefixKernel_ae_live_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) (top : Lines) :
    ∀ᵐ history ∂backwardPrefixKernel schedule hpath presentations epsilon count hcount top,
      schedule.definition73GrowingLivePhaseReader hpath presentations count hcount history = top := by
  revert hcount top
  induction count with
  | zero =>
    intro hcount top
    letI : StandardBorelSpace (PhasePoint d) := inferInstance
    letI : StandardBorelSpace (Definition73LocalPhaseTimeOutput d) :=
      StandardBorelSpace.prod
    letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) :=
      StandardBorelSpace.pi_countable
    letI : StandardBorelSpace (Fin 0 → Definition73LocalPhaseTimeOutput d) :=
      StandardBorelSpace.pi_countable
    haveI : MeasurableSingletonClass (Definition73GrowingHistoryPrefix d M 0) := inferInstance
    rw [backwardPrefixKernel_zero, backwardPrefixZero, Kernel.deterministic_apply, ae_dirac_eq]
    exact actualZeroLive_backwardZeroHistory schedule hpath presentations hcount top
  | succ count ih =>
    intro hcount top
    have hprevious : count ≤ M.atomCount := Nat.le_trans (Nat.le_succ count) hcount
    letI := isSFiniteKernel_backwardPrefixKernel (d := d)
      schedule hpath presentations epsilon count hprevious
    rw [backwardPrefixKernel_succ]
    exact backwardPrefixSuccessor_ae_live_readback schedule hpath presentations
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩ epsilon _
      (fun past => ih hprevious past) top

/-- The actual live marginal of each backward fiber is its ACTUAL mass
times Dirac at the supplied top. Zero and infinite masses are preserved;
this statement does not normalize the backward history kernel. -/
theorem backwardPrefixKernel_map_live
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) (top : Lines) :
    (backwardPrefixKernel schedule hpath presentations epsilon count hcount top).map
        (schedule.definition73GrowingLivePhaseReader hpath presentations count hcount) =
      (backwardPrefixKernel schedule hpath presentations epsilon count hcount top Set.univ) •
        Measure.dirac top := by
  rw [Measure.map_congr
    (backwardPrefixKernel_ae_live_readback schedule hpath presentations epsilon count hcount top)]
  exact Measure.map_const _ _

end

end Boltzmann.Molecule.BackwardPrefixReadback
