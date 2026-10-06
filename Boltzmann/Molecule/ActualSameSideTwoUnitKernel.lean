module

public import Boltzmann.Molecule.ActualNativeFreeSpine
public import Boltzmann.Molecule.Definition91ActualTwoFixedBottomSource
public import Boltzmann.Molecule.Definition91ActualTwoFixedTopSource
public import Boltzmann.Molecule.Definition91ActualTwoFixedTopNormalization
public import Boltzmann.Molecule.Definition73GrowingFuturePrefixDomination

/-!
# Unit mass bound for the actual same-side-two kept O kernel

Use the SAME factory-chosen family, side and copied fixed tuple as
sameSideStepKernel. Both original fixed-side descriptions give the literal
child epsilon factor one. The bottom fiber is the actual contact law; the
top O fiber is its actual live-line update. Their zero/Dirac alternatives
give mass at most one, without an ambient-AE or probability assumption.
This is one constructor estimate, not a finite spatial trace assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSameSideTwoUnitKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open ReviewerP814MixedTwoNativeInsertion ReviewerP814MixedTwoAnchorReadback
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open BackwardPrefixSuccessor LiveLineJointReversal
open scoped ENNReal

noncomputable section

private theorem top_unit_bound {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (allO : ∀ atom : M.Atom, M.atomKind atom = .O)
    (allTopFixed : ∀ edge : M.TopEnd, edge.1 ∈ M.fixedEndEdges)
    (epsilon : ℝ) (fixed : FixedTopPhase d M) :
    (∫⁻ _state, (1 : ℝ≥0∞)
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ 1 := by
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let top := ActualTwoFixedTopSource.originalTopFromFixed hpath allTopFixed fixed
  let owners := actualBottomOwnerPair schedule presentations index
  have measurableUpdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      (output.2, Function.update (Function.update top owners.1 output.1.1)
        owners.2 output.1.2)) := by fun_prop
  rw [ActualTwoFixedTopSource.lintegral_retainedFixedTopKernel_eq_local
    schedule hpath presentations one allTopFixed epsilon fixed measurable_const]
  rw [actualReverseLiveKernel_of_O schedule hpath presentations
    (⟨0, by omega⟩ : Fin M.atomCount) epsilon (allO _)]
  rw [forwardLiveLineKernel_apply_phaseTime]
  rw [lintegral_map measurable_const measurableUpdate]
  simp only [lintegral_const, one_mul]
  exact definition73PhaseTimeRegularContactKernel_apply_univ_le_one _ _ _

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "awf" => generalCutOutputData_wellFormed source wf S true
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

private def copied (full : source.IsFull) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A)) :
    Definition73FixedPhaseConfiguration d (B) :=
  generalCutOutputFixedParameters source wf S d false
    (generalCutAnchoredParameters source wf S d (full_original_fixed source full d)
      (definition73RestrictStarPhase d (A) state.1, state.2))

/-- The genuine chosen same-side-two kept kernel has normalized mass at
most one at EVERY current free state. No clock, cap, regularity or
finite-continuation premise is supplied; the native zero fibers remain. -/
theorem sameSideStepKernel_unit_bound
    (full : source.IsFull) (shape : (B).PieceIsTwo Finset.univ Finset.univ)
    (sameSide : (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ (B).IsBottomEnd edge) ∨
      (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ (B).IsTopEnd edge))
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
        (∫⁻ _output, (1 : ℝ≥0∞)
          ∂sameSideStepKernel deletion full shape sameSide d epsilon state) ≤ 1 := by
  classical
  let witnesses := ActualSameSideTwoNativeSource.exists_original_eq_free_native
    deletion full shape sameSide (canonicalSchedule wf)
      (canonicalSchedule deletion.targetWellFormed) (canonicalSchedule awf)
      (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed) (canonicalFamily awf)
  let pB := witnesses.choose_spec.choose
  let side := witnesses.choose_spec.choose_spec.choose_spec.choose
  have info := witnesses.choose_spec.choose_spec.choose_spec.choose_spec
  let one := info.1
  let schedule := canonicalSchedule bwf
  have onlyAtom (other : (B).Atom) : other = witnesses.choose := by
    obtain ⟨sole, all, _degree⟩ := shape
    have same (a : (B).Atom) : a = sole :=
      Finset.mem_singleton.mp (all ▸ Finset.mem_univ a)
    exact (same other).trans (same witnesses.choose).symm
  have allO (atom : (B).Atom) : (B).atomKind atom = .O := by
    rw [onlyAtom atom]
    exact info.2.1
  have fixedSide : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
      match side with
      | .bottom => (B).IsBottomEnd edge
      | .top => (B).IsTopEnd edge := info.2.2.2.1
  let nativeAt : Side → Kernel (Definition73FixedPhaseConfiguration d (B))
      (Definition73AllEdgeRealAssociatedVariables d (B)) := fun selected => match selected with
    | .bottom => (retainedFixedBottomKernel schedule pB epsilon).comap
        (fun fixed (edge : FixedBottomEdge (B)) => fixed ⟨edge.1.val, edge.property⟩)
        (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    | .top => (retainedFixedTopKernel schedule (bwf).linePathWellFormed pB epsilon).comap
        (fun fixed (edge : FixedTopEdge (B)) => fixed ⟨edge.1.val, edge.property⟩)
        (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  let native := nativeAt side
  letI : IsSFiniteKernel native := by
    cases hside : side with
    | bottom =>
        letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule pB epsilon
        simp only [native, nativeAt, hside]
        infer_instance
    | top =>
        letI := isSFiniteKernel_retainedFixedTopKernel (d := d)
          schedule (bwf).linePathWellFormed pB epsilon
        simp only [native, nativeAt, hside]
        infer_instance
  have bound (fixed : Definition73FixedPhaseConfiguration d (B)) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
        (∫⁻ _child, (1 : ℝ≥0∞) ∂native fixed) ≤ 1 := by
    cases hside : side with
    | bottom =>
        have fixedB : ∀ edge : (B).Edge,
            edge ∈ (B).fixedEndEdges ↔ (B).IsBottomEnd edge := by
          simpa only [hside] using fixedSide
        rw [ActualTwoFixedBottomSource.associatedEpsilonFactor_eq_one
          (bwf).linePathWellFormed pB fixedB epsilon, ENNReal.ofReal_one, one_mul]
        simp only [native, nativeAt, hside, Kernel.comap_apply]
        rw [ActualTwoFixedBottomSource.lintegral_retainedFixedBottomKernel_eq_local
          schedule pB one fixedB epsilon _ measurable_const]
        simp only [lintegral_const, one_mul]
        exact definition73PhaseTimeRegularContactKernel_apply_univ_le_one _ _ _
    | top =>
        have fixedT : ∀ edge : (B).Edge,
            edge ∈ (B).fixedEndEdges ↔ (B).IsTopEnd edge := by
          simpa only [hside] using fixedSide
        rw [ActualTwoFixedTopNormalization.associatedEpsilonFactor_eq_one
          (bwf).linePathWellFormed pB fixedT epsilon, ENNReal.ofReal_one, one_mul]
        simp only [native, nativeAt, hside, Kernel.comap_apply]
        exact top_unit_bound schedule (bwf).linePathWellFormed pB one allO
          (fun edge => (fixedT edge.1).mpr edge.2) epsilon _
  have hcopied : Measurable (copied deletion full d) :=
    (measurable_generalCutOutputFixedParameters source wf S d false).comp
      ((measurable_generalCutAnchoredParameters source wf S d (full_original_fixed source full d)).comp
        (((measurable_definition73RestrictStarPhase d (A)).comp measurable_fst).prodMk measurable_snd))
  have read : (∫⁻ _output, (1 : ℝ≥0∞)
      ∂sameSideStepKernel deletion full shape sameSide d epsilon state) =
      ∫⁻ _child, (1 : ℝ≥0∞) ∂native (copied deletion full d state) := by
    change (∫⁻ _output, (1 : ℝ≥0∞)
      ∂((Kernel.id.prod (native.comap (copied deletion full d) hcopied)).map
        (recoverOriginalCutPair source wf S d)) state) = _
    rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d)
      state measurable_const]
    exact Kernel.lintegral_id_prod measurable_const _ state
  rw [read]
  exact bound (copied deletion full d state)

end

end Boltzmann.Molecule.ActualSameSideTwoUnitKernel
