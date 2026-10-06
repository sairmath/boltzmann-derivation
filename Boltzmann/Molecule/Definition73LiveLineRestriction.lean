module

public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor

/-!
# Genuine local live-kernel restriction along an injective line map

Locked source: Definition 7.3(1)--(2), equations (7.3)--(7.4), and Remark 7.7.
A submolecule retaining the two actual ordered owner lines has exactly the
same local contact law after restriction. The reader retains the original
signed time and every target line. Both source and target kernels are the
existing actual kernels, not measures defined by transporting one another.

This supplies the local step for a separate backward-prefix restriction
induction. It assumes only the explicit finite owner/kind correspondence;
no measure equality, support, positivity, fullness, or mass-one premise.
-/

@[expose] public section



set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LiveLineRestriction

open Classical MeasureTheory ProbabilityTheory
open LiveLineJointReversal BackwardPrefixSuccessor
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M N : RawIncidence} {d : ℕ}

/-- Restrict the live tuple along literal retained line identities. -/
def lineRestrict (e : N.Line ↪ M.Line)
    (live : Definition73LinePhaseConfiguration d M) :
    Definition73LinePhaseConfiguration d N := fun line => live (e line)

theorem measurable_lineRestrict (e : N.Line ↪ M.Line) :
    Measurable (lineRestrict (d := d) e) := by
  exact measurable_pi_iff.mpr fun line => measurable_pi_apply (e line)

/-- The signed clock is retained verbatim, together with the restricted live tuple. -/
def stepRestrict (e : N.Line ↪ M.Line)
    (step : ℝ × Definition73LinePhaseConfiguration d M) :
    ℝ × Definition73LinePhaseConfiguration d N :=
  (step.1, lineRestrict e step.2)

theorem measurable_stepRestrict (e : N.Line ↪ M.Line) :
    Measurable (stepRestrict (d := d) e) :=
  measurable_fst.prodMk ((measurable_lineRestrict e).comp measurable_snd)

/-- Literal two-line replacement commutes with injective restriction,
retaining every target spectator coordinate without an AE hypothesis. -/
theorem lineRestrict_two_update (e : N.Line ↪ M.Line)
    (first second : N.Line) (live : Definition73LinePhaseConfiguration d M)
    (pair : PhasePoint d × PhasePoint d) :
    lineRestrict e
        (Function.update (Function.update live (e first) pair.1) (e second) pair.2) =
      Function.update (Function.update (lineRestrict e live) first pair.1) second pair.2 := by
  funext line
  by_cases hsecond : line = second
  · subst line
    simp [lineRestrict]
  · have sourceSecond : e line ≠ e second := fun h => hsecond (e.injective h)
    by_cases hfirst : line = first
    · subst line
      simp [lineRestrict, hsecond, sourceSecond]
    · have sourceFirst : e line ≠ e first := fun h => hfirst (e.injective h)
      simp [lineRestrict, hsecond, hfirst, sourceSecond, sourceFirst]

/-- Exact pushforward of the genuine reverse C kernel. Only coordinates
outside the retained injection disappear; time and the contact law do not. -/
theorem reverseCollisionLiveLineKernel_map_restrict (e : N.Line ↪ M.Line)
    (first second : N.Line) (distinct : first ≠ second)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M) :
    (reverseCollisionLiveLineKernel (e first) (e second)
        (fun same => distinct (e.injective same)) epsilon top).map (stepRestrict e) =
      reverseCollisionLiveLineKernel first second distinct epsilon (lineRestrict e top) := by
  have hreader : Measurable
      (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
        (output.1, Function.update (Function.update top (e first) output.2.1)
          (e second) output.2.2)) := by fun_prop
  rw [reverseCollisionLiveLineKernel_apply,
    Measure.map_map (measurable_stepRestrict e) hreader,
    reverseCollisionLiveLineKernel_apply]
  apply congrArg (fun reader =>
    (CollisionJointReversal.reverseContactKernel d epsilon
      (top (e first), top (e second))).map reader)
  funext output
  apply Prod.ext
  · rfl
  exact lineRestrict_two_update e first second top output.2

/-- The same exact restriction for the actual forward contact kernel,
including the unchanged-time O law and its possible zero fibers. -/
theorem forwardLiveLineKernel_map_restrict (e : N.Line ↪ M.Line)
    (first second : N.Line) (distinct : first ≠ second)
    (kind : AtomKind) (epsilon : ℝ) (input : Definition73LinePhaseConfiguration d M) :
    (forwardLiveLineKernel (e first) (e second)
        (fun same => distinct (e.injective same)) kind epsilon input).map (stepRestrict e) =
      forwardLiveLineKernel first second distinct kind epsilon (lineRestrict e input) := by
  have hreader : Measurable
      (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
        (output.1, Function.update (Function.update input (e first) output.2.1)
          (e second) output.2.2)) := by fun_prop
  rw [forwardLiveLineKernel_apply,
    Measure.map_map (measurable_stepRestrict e) hreader, forwardLiveLineKernel_apply]
  apply congrArg (fun reader =>
    (definition73RegularContactKernel d kind (epsilon,
      (input (e first), input (e second)))).map reader)
  funext output
  apply Prod.ext
  · rfl
  exact lineRestrict_two_update e first second input output.2

/-- Actual scheduled local kernels agree under the literal retained-line
map when the same ordered owners and atom kind have been established.
The kernel equality is proved here, not included among the hypotheses. -/
theorem actualReverseLiveKernel_map_restrict (e : N.Line ↪ M.Line)
    (sourceSchedule : M.Definition73AtomLinearization) (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (sourceIndex : Fin M.atomCount)
    (targetSchedule : N.Definition73AtomLinearization) (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (targetIndex : Fin N.atomCount)
    (owners :
      (e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1,
        e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2) =
      actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex)
    (kind : M.atomKind (sourceSchedule.atomAt sourceIndex) =
      N.atomKind (targetSchedule.atomAt targetIndex))
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M) :
    (actualReverseLiveKernel sourceSchedule sourcePath sourcePresentations sourceIndex
      epsilon top).map (stepRestrict e) =
      actualReverseLiveKernel targetSchedule targetPath targetPresentations targetIndex
        epsilon (lineRestrict e top) := by
  have firstEq : e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1 =
      (actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex).1 :=
    congrArg Prod.fst owners
  have secondEq : e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2 =
      (actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex).2 :=
    congrArg Prod.snd owners
  cases sourceKind : M.atomKind (sourceSchedule.atomAt sourceIndex) with
  | C =>
    rw [actualReverseLiveKernel_of_C sourceSchedule sourcePath sourcePresentations
      sourceIndex epsilon sourceKind,
      actualReverseLiveKernel_of_C targetSchedule targetPath targetPresentations
        targetIndex epsilon (kind.symm.trans sourceKind)]
    simpa only [firstEq, secondEq] using
      reverseCollisionLiveLineKernel_map_restrict e
        (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1
        (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2
        (actualBottomOwnerPair_distinct targetSchedule targetPath targetPresentations targetIndex)
        epsilon top
  | O =>
    rw [actualReverseLiveKernel_of_O sourceSchedule sourcePath sourcePresentations
      sourceIndex epsilon sourceKind,
      actualReverseLiveKernel_of_O targetSchedule targetPath targetPresentations
        targetIndex epsilon (kind.symm.trans sourceKind)]
    simpa only [firstEq, secondEq] using
      forwardLiveLineKernel_map_restrict e
        (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1
        (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2
        (actualBottomOwnerPair_distinct targetSchedule targetPath targetPresentations targetIndex)
        .O epsilon top

end

end Boltzmann.Molecule.LiveLineRestriction
