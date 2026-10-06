module

public import Boltzmann.Molecule.ActualSameSideTwoNativeSource
public import Boltzmann.Molecule.ActualNormalThreeNativeSource
public import Boltzmann.Molecule.ActualGeneralFreeFullness
public import Boltzmann.Molecule.ActualMixedTwoFactoryConsumer
public import Boltzmann.Molecule.Definition818ActualProfileCutTree
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Actual finite free-spine composition of native O fixed children

A geometric witness restricts the EXISTING actual CutTree: each fixed child
is a leaf, and the current co-singleton O-deletion cut is genuinely mixed-two
or normal-three, or same-side-two. It has no source-law field.
The free child is recursively
integrated, followed by the independently defined native fixed kernel at its
SAME dependent copied tuple. The complete original state is recovered after
each step; no later-dependent observable or empty component is discarded.

Native families are chosen from the proved one-node factories before dimension,
epsilon and tests. Measure.bind retains zero and infinite masses without a
probability premise. This does not prove arbitrary canonical-word coverage,
general C/fixed-child iteration, or full P8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeFreeSpine

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery ReviewerP814MixedTwoNativeInsertion
open ActualOneAtomMixedOFixedEvaluation RetainedFixedBottomDisintegration
open RetainedFixedTopDisintegration ActualProfileCutTree ActualGeneralFreeFullness
open scoped ENNReal ProbabilityTheory

noncomputable section

abbrev canonicalSchedule {data : MoleculeData} (wf : data.WellFormed) :=
  wf.parentAcyclic.definition73AtomLinearization

abbrev canonicalFamily {data : MoleculeData} (wf : data.WellFormed) :=
  wf.definition73AtomBranchPresentationFamily

def actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  (canonicalSchedule wf).definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

/-- Only actual geometry restricts the existing tree. Fixed-side leaves are
not silently replaced by their connected components or normalized measures. -/
inductive FreeSpine : {data : MoleculeData} → {wf : data.WellFormed} →
    CutTree data wf → Type
  | leaf (data : MoleculeData) (wf : data.WellFormed) :
      FreeSpine (.leaf data wf)
  | normalThree {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (rest : FreeSpine free) :
      FreeSpine (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | sameSideTwo {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
          Finset.univ Finset.univ)
      (sameSide : (∀ edge : (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.Edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.Edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (rest : FreeSpine free) :
      FreeSpine (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | mixedTwo {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
          Finset.univ Finset.univ)
      (upper lower : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.Port)
      (upperSide : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portSide upper = .top)
      (lowerSide : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portSide lower = .bottom)
      (upperFixed : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
          ((generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
              .nonemptyEnd .fixed)
      (lowerFixed : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
          ((generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
              .nonemptyEnd .fixed)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (rest : FreeSpine free) :
      FreeSpine (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))

private def copied (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence :=
  generalCutOutputFixedParameters data wf selection d false
    (generalCutAnchoredParameters data wf selection d (full_original_fixed data full d)
      (definition73RestrictStarPhase d _ state.1, state.2))

private theorem measurable_copied (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ) :
    Measurable (copied data wf selection full d) :=
  (measurable_generalCutOutputFixedParameters data wf selection d false).comp
    ((measurable_generalCutAnchoredParameters data wf selection d
      (full_original_fixed data full d)).comp
      (((measurable_definition73RestrictStarPhase d _).comp measurable_fst).prodMk
        measurable_snd))

private def recoveredKernel (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (native : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence)) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  ((Kernel.id : Kernel
    (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)).prod
    (native.comap (copied data wf selection full d)
    (measurable_copied data wf selection full d))).map
      (recoverOriginalCutPair data wf selection d)

private theorem lintegral_recoveredKernel (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (native : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence))
    [IsSFiniteKernel native]
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ output, Q output ∂recoveredKernel data wf selection full d native state) =
      ∫⁻ output, Q (recoverOriginalCutPair data wf selection d (state, output))
        ∂native (copied data wf selection full d state) := by
  unfold recoveredKernel
  rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair data wf selection d) state hQ]
  exact Kernel.lintegral_id_prod
    (hQ.comp (measurable_recoverOriginalCutPair data wf selection d)) _ state

private def sideKernel (data : MoleculeData) (wf : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (side : Side) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  match side with
  | .bottom => (retainedFixedBottomKernel (d := d)
      (canonicalSchedule wf) presentations epsilon).comap
      (fun (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (edge : FixedBottomEdge data.incidence) => fixed ⟨edge.1.val, edge.property⟩)
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  | .top => (retainedFixedTopKernel (d := d) (canonicalSchedule wf) wf.linePathWellFormed
      presentations epsilon).comap
      (fun (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (edge : FixedTopEdge data.incidence) => fixed ⟨edge.1.val, edge.property⟩)
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

private theorem sideKernel_sfinite (data : MoleculeData) (wf : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (side : Side) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (sideKernel data wf presentations side d epsilon) := by
  cases side with
  | bottom =>
      letI := isSFiniteKernel_retainedFixedBottomKernel (d := d)
        (canonicalSchedule wf) presentations epsilon
      unfold sideKernel
      infer_instance
  | top =>
      letI := isSFiniteKernel_retainedFixedTopKernel (d := d)
        (canonicalSchedule wf) wf.linePathWellFormed presentations epsilon
      unfold sideKernel
      infer_instance

def normalStepKernel {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)).incidence)
      (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
  let witnesses := ActualNormalThreeNativeSource.exists_original_eq_free_native
    deletion full shape (canonicalSchedule deletion.sourceWellFormed)
      (canonicalSchedule deletion.targetWellFormed) (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
      (canonicalFamily deletion.sourceWellFormed) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
  let pB := witnesses.choose_spec.choose
  let side := witnesses.choose_spec.choose_spec.choose_spec.choose
  recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d
    (sideKernel (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) pB side d epsilon)

theorem normal_step_source {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ) :
    actualSource source deletion.sourceWellFormed d epsilon =
      (actualSource (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) d epsilon).bind
        (normalStepKernel deletion full shape d epsilon) := by
  let witnesses := ActualNormalThreeNativeSource.exists_original_eq_free_native
    deletion full shape (canonicalSchedule deletion.sourceWellFormed)
      (canonicalSchedule deletion.targetWellFormed) (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
      (canonicalFamily deletion.sourceWellFormed) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
  let pB := witnesses.choose_spec.choose
  let side := witnesses.choose_spec.choose_spec.choose_spec.choose
  have law := witnesses.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  let native := sideKernel (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) pB side d epsilon
  letI : IsSFiniteKernel native := sideKernel_sfinite (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) pB side d epsilon
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [Measure.lintegral_bind
    (normalStepKernel deletion full shape d epsilon).measurable.aemeasurable hQ.aemeasurable]
  change (∫⁻ state, Q state ∂actualSource source deletion.sourceWellFormed d epsilon) =
    ∫⁻ state, ∫⁻ output, Q output
      ∂recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d native state
      ∂actualSource (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) d epsilon
  simp_rw [lintegral_recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d native _ Q hQ]
  have actual := law d epsilon Q hQ
  cases hside : side
  all_goals
    change witnesses.choose_spec.choose_spec.choose_spec.choose = _ at hside
    dsimp only at actual
    rw [hside] at actual
    simpa only [actualSource, native, sideKernel, side, hside,
      Kernel.comap_apply, copied] using actual

def sameSideStepKernel {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide : (∀ edge : (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.Edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.Edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))
    (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)).incidence)
      (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
  let witnesses := ActualSameSideTwoNativeSource.exists_original_eq_free_native
    deletion full shape sameSide (canonicalSchedule deletion.sourceWellFormed)
      (canonicalSchedule deletion.targetWellFormed) (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
      (canonicalFamily deletion.sourceWellFormed) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
  let pB := witnesses.choose_spec.choose
  let side := witnesses.choose_spec.choose_spec.choose_spec.choose
  recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d
    (sideKernel (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) pB side d epsilon)

theorem same_side_step_source {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide : (∀ edge : (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.Edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.Edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))
    (d : ℕ) (epsilon : ℝ) :
    actualSource source deletion.sourceWellFormed d epsilon =
      (actualSource (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) d epsilon).bind
        (sameSideStepKernel deletion full shape sameSide d epsilon) := by
  let witnesses := ActualSameSideTwoNativeSource.exists_original_eq_free_native
    deletion full shape sameSide (canonicalSchedule deletion.sourceWellFormed)
      (canonicalSchedule deletion.targetWellFormed) (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
      (canonicalFamily deletion.sourceWellFormed) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
  let pB := witnesses.choose_spec.choose
  let side := witnesses.choose_spec.choose_spec.choose_spec.choose
  have law := witnesses.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  let native := sideKernel (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) pB side d epsilon
  letI : IsSFiniteKernel native := sideKernel_sfinite (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false) pB side d epsilon
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [Measure.lintegral_bind
    (sameSideStepKernel deletion full shape sameSide d epsilon).measurable.aemeasurable hQ.aemeasurable]
  change (∫⁻ state, Q state ∂actualSource source deletion.sourceWellFormed d epsilon) =
    ∫⁻ state, ∫⁻ output, Q output
      ∂recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d native state
      ∂actualSource (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) d epsilon
  simp_rw [lintegral_recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d native _ Q hQ]
  have actual := law d epsilon Q hQ
  cases hside : side
  all_goals
    change witnesses.choose_spec.choose_spec.choose_spec.choose = _ at hside
    dsimp only at actual
    rw [hside] at actual
    simpa only [actualSource, native, sideKernel, side, hside,
      Kernel.comap_apply, copied] using actual

def mixedStepKernel {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.Port)
    (upperSide : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portSide upper = .top)
    (lowerSide : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portSide lower = .bottom)
    (upperFixed : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.edgeForm (((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.edgeForm (((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portEdge lower) = .nonemptyEnd .fixed)
    (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)).incidence)
      (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
  let witnesses := ReviewerP814MixedTwoActualFactoryConsumer.exists_actual_mixed_two_source_insertion
    deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
      (canonicalSchedule deletion.sourceWellFormed) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)) (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false))
      (canonicalFamily deletion.sourceWellFormed) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
  let one := witnesses.choose
  let pB := witnesses.choose_spec.choose
  let bottom := witnesses.choose_spec.choose_spec.choose
  let fixed := witnesses.choose_spec.choose_spec.choose_spec.choose
  recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d
    (mixedFixedKernel (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).linePathWellFormed pB one bottom fixed epsilon)

theorem mixed_step_source {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.Port)
    (upperSide : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portSide upper = .top)
    (lowerSide : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portSide lower = .bottom)
    (upperFixed : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.edgeForm (((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.edgeForm (((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portEdge lower) = .nonemptyEnd .fixed)
    (d : ℕ) (epsilon : ℝ) :
    actualSource source deletion.sourceWellFormed d epsilon =
      (actualSource (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) d epsilon).bind
        (mixedStepKernel deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
          d epsilon) := by
  let witnesses := ReviewerP814MixedTwoActualFactoryConsumer.exists_actual_mixed_two_source_insertion
    deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
      (canonicalSchedule deletion.sourceWellFormed) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)) (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false))
      (canonicalFamily deletion.sourceWellFormed) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true))
  let one := witnesses.choose
  let pB := witnesses.choose_spec.choose
  let bottom := witnesses.choose_spec.choose_spec.choose
  let fixed := witnesses.choose_spec.choose_spec.choose_spec.choose
  have law := witnesses.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  let native := mixedFixedKernel (d := d) (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false))
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).linePathWellFormed pB one bottom fixed epsilon
  letI := (pB ((canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).atomAt
    (Fin.cast one.symm (0 : Fin 1)))).isSFiniteKernel_definition73RawAtomStateKernel
      (d := d) epsilon
  letI : IsSFiniteKernel native := by
    dsimp only [native, mixedFixedKernel]
    infer_instance
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [Measure.lintegral_bind
    (mixedStepKernel deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
      d epsilon).measurable.aemeasurable hQ.aemeasurable]
  change (∫⁻ state, Q state ∂actualSource source deletion.sourceWellFormed d epsilon) =
    ∫⁻ state, ∫⁻ output, Q output
      ∂recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d native state
      ∂actualSource (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) (generalCutOutputData_wellFormed source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true) d epsilon
  simp_rw [lintegral_recoveredKernel source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full d native _ Q hQ]
  exact law d epsilon Q hQ


/-- Actual native composition. Every node samples its native fixed child
only AFTER the recursively constructed whole free state, retaining its
dependent copied boundary and complete original-state recovery. -/
def nativeMeasure {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : FreeSpine tree) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  match spine with
  | .leaf data wf => actualSource data wf d epsilon
  | .normalThree deletion shape _free rest =>
      (nativeMeasure rest (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) d epsilon).bind
          (normalStepKernel deletion full shape d epsilon)
  | .sameSideTwo deletion shape sameSide _free rest =>
      (nativeMeasure rest (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) d epsilon).bind
          (sameSideStepKernel deletion full shape sameSide d epsilon)
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed _free rest =>
      (nativeMeasure rest (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) d epsilon).bind
          (mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon)

private theorem nativeMeasure_eq_canonical {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : FreeSpine tree) :
    ∀ (full : data.IsFull) (d : ℕ) (epsilon : ℝ),
      nativeMeasure spine full d epsilon = actualSource data wf d epsilon := by
  induction spine with
  | leaf data wf => intro full d epsilon; rfl
  | normalThree deletion shape free rest ih =>
      intro full d epsilon
      change (nativeMeasure rest _ d epsilon).bind
        (normalStepKernel deletion full shape d epsilon) = _
      rw [ih]
      exact (normal_step_source deletion full shape d epsilon).symm
  | sameSideTwo deletion shape sameSide free rest ih =>
      intro full d epsilon
      change (nativeMeasure rest _ d epsilon).bind
        (sameSideStepKernel deletion full shape sameSide d epsilon) = _
      rw [ih]
      exact (same_side_step_source deletion full shape sameSide d epsilon).symm
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free rest ih =>
      intro full d epsilon
      change (nativeMeasure rest _ d epsilon).bind
        (mixedStepKernel deletion full shape upper lower upperSide lowerSide
          upperFixed lowerFixed d epsilon) = _
      rw [ih]
      exact (mixed_step_source deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon).symm

/-- Finite genuine native insertion, for ANY original schedule/presentations.
No step equality, incoming alignment, child fullness or source normalization
is supplied. The witness only specifies the proved geometric branch range. -/
theorem nativeMeasure_eq_scheduledRegularJointMeasure
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : FreeSpine tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ) :
    nativeMeasure spine full d epsilon =
      schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon := by
  rw [nativeMeasure_eq_canonical]
  exact (canonicalSchedule wf).definition73ScheduledRegularJointMeasure_eq_of_choices
    schedule wf.linePathWellFormed (canonicalFamily wf) presentations epsilon

/-- SAME complete original continuation under the constructed
finite native measure, including all fixed/free/empty coordinates and clocks.
The measure identity is proved above, not an input to this application. -/
theorem lintegral_nativeMeasure_eq_original
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : FreeSpine tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ state, Q state ∂nativeMeasure spine full d epsilon) =
      ∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  rw [nativeMeasure_eq_scheduledRegularJointMeasure spine full schedule presentations d epsilon]

/-!
## Existing step accessibility for selected angular extraction

The public step/source names above expose their original definitions and
proved integrated laws unchanged. They do not assert pointwise angular
identities. The following instances support the kept-step continuation
in the direct heterogeneous FreeSpine induction; no new execution carrier
or source representation is introduced.
-/

/-- S-finiteness of the existing complete-state recovery composite.
Only native comap/product/map closure is used; its state and copied
parameters remain those of the unchanged actual step definition. -/
private theorem recoveredKernel_sfinite (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (native : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence))
    (_hNative : IsSFiniteKernel native) :
    IsSFiniteKernel (recoveredKernel data wf selection full d native) := by
  letI := _hNative
  unfold recoveredKernel
  infer_instance

/-- The SAME actual normal-three step is s-finite. Its local family and
side still come from the existing source factory, independently of Q. -/
instance sFinite_normalStepKernel {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (normalStepKernel deletion full shape d epsilon) := by
  unfold normalStepKernel
  apply recoveredKernel_sfinite
  exact sideKernel_sfinite _ _ _ _ d epsilon

/-- A kept same-side-two step remains the exact existing native kernel,
with enough s-finiteness for joint parameter-dependent continuation. -/
instance sFinite_sameSideStepKernel {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide : (∀ edge : (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.Edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.Edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔ (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))
    (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (sameSideStepKernel deletion full shape sameSide d epsilon) := by
  unfold sameSideStepKernel
  apply recoveredKernel_sfinite
  exact sideKernel_sfinite _ _ _ _ d epsilon

attribute [local instance]
  RawIncidence.Definition73AtomBranchPresentation.isSFiniteKernel_definition73RawAtomStateKernel in
/-- The kept mixed-two step is s-finite by the ORIGINAL raw atom kernel
and the existing scalar-one mixed fixed chart, without a mass-one premise. -/
instance sFinite_mixedStepKernel {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.Port)
    (upperSide : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portSide upper = .top)
    (lowerSide : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portSide lower = .bottom)
    (upperFixed : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.edgeForm (((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : ((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.edgeForm (((generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) false)).incidence.portEdge lower) = .nonemptyEnd .fixed)
    (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (mixedStepKernel deletion full shape upper lower
      upperSide lowerSide upperFixed lowerFixed d epsilon) := by
  unfold mixedStepKernel
  apply recoveredKernel_sfinite
  unfold mixedFixedKernel
  infer_instance

end

end Boltzmann.Molecule.ActualNativeFreeSpine
