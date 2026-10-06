module

public import Boltzmann.Molecule.ActualNormalCSourceReadback
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Scalar-one actual normal-C phase split and complete free-prefix source

Choose the actual C2250 line sum once, before analytic parameters. Its
free summand is the literal original-line projection and its Unit summand
is the genuine omitted C-only strand. Existing finite-Pi reindexing,
sum splitting and singleton packing preserve native volume with scalar one.

The final theorem applies that volume identity to C2252's complete joint
test, then uses the actual free child's already proved joint backward
reconstruction in reverse. Thus the original pre-last forward source is
the actual free full forward source together with one native phase, under
the full reconstructed original current-state/history test. No contact
fiber, history marginal or arbitrary conditional law is normalized.

This is still a prefix-source theorem. The last-C step, actual raw-cut
reader and copied-fixed parameters remain downstream; no original raw
source insertion or complete (9.66) is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCPhaseSplit

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback BackwardPrefixJoint BackwardSpectatorReconstruction
open LiveLineRestriction GrowingPrefixForwardJoint
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

/-- The presentation already furnished by the actual missing-line
producer. This choice precedes every dimension, radius, phase and Q. -/
def sitePresentation (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    (M).Definition73AtomBranchPresentation site :=
  Classical.choose
    (ActualNormalCLineInjective.exists_lineSumEquiv source wf site full kind shape)

/-- C2250's exact line sum, not a cardinality-chosen replacement map. -/
def lineSumEquiv (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    (Free).Line ⊕ Unit ≃ (M).Line :=
  Classical.choose (Classical.choose_spec
    (ActualNormalCLineInjective.exists_lineSumEquiv source wf site full kind shape))

theorem lineSumEquiv_spec (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    (∀ line : (Free).Line,
      lineSumEquiv source wf site full kind shape (Sum.inl line) =
        freeLineEmbedding source wf site full kind shape line) ∧
    lineSumEquiv source wf site full kind shape (Sum.inr ()) =
      (M).lineOfEdge ((M).portEdge
        (sitePresentation source wf site full kind shape).bottomSecond) ∧
    (M).edgeForm ((M).portEdge
      (sitePresentation source wf site full kind shape).bottomSecond) = .nonemptyEnd .free ∧
    (M).edgeForm ((M).portEdge
      (sitePresentation source wf site full kind shape).topSecond) = .nonemptyEnd .free ∧
    (M).edgesOfLine ((M).lineOfEdge ((M).portEdge
      (sitePresentation source wf site full kind shape).bottomSecond)) =
      {(M).portEdge (sitePresentation source wf site full kind shape).bottomSecond,
        (M).portEdge (sitePresentation source wf site full kind shape).topSecond} :=
  Classical.choose_spec (Classical.choose_spec
    (ActualNormalCLineInjective.exists_lineSumEquiv source wf site full kind shape))

theorem lineSumEquiv_inl (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (line : (Free).Line) :
    lineSumEquiv source wf site full kind shape (Sum.inl line) =
      freeLineEmbedding source wf site full kind shape line :=
  (lineSumEquiv_spec source wf site full kind shape).1 line

/-- Exactly the additional original line, with its actual C-port reader
and complete two-free-edge fiber recorded in `lineSumEquiv_spec`. -/
def missingLine (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    : (M).Line :=
  lineSumEquiv source wf site full kind shape (Sum.inr ())

theorem missingLine_eq_bottomSecond (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    :
    missingLine source wf site full kind shape =
      (M).lineOfEdge ((M).portEdge
        (sitePresentation source wf site full kind shape).bottomSecond) :=
  (lineSumEquiv_spec source wf site full kind shape).2.1

/-- Reindex by the actual line sum, split its two literal summands, and
pack the Unit block by the existing singleton-phase equivalence. -/
def phaseSplit (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) :
    Definition73LinePhaseConfiguration d (M) ≃ᵐ
      Definition73LinePhaseConfiguration d (Free) × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft (fun _ : (M).Line => PhasePoint d)
    (lineSumEquiv source wf site full kind shape)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Free).Line ⊕ Unit => PhasePoint d)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.refl (Definition73LinePhaseConfiguration d (Free)))
        (MeasurableEquiv.funUnique Unit (PhasePoint d))))

/-- The chart reads the actual free old-line projection and the one
actual omitted line, preserving every original empty-line coordinate. -/
theorem phaseSplit_apply (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (top : Definition73LinePhaseConfiguration d (M)) :
    phaseSplit source wf site full kind shape d top =
      (lineRestrict (freeLineEmbedding source wf site full kind shape) top,
        top (missingLine source wf site full kind shape)) := by
  apply Prod.ext
  · funext line
    change top (lineSumEquiv source wf site full kind shape (Sum.inl line)) =
      top (freeLineEmbedding source wf site full kind shape line)
    exact congrArg top (lineSumEquiv_inl source wf site full kind shape line)
  · rfl

/-- Reconstruct the ENTIRE original live tuple from its actual free
tuple and the native phase on the genuine omitted C-only line. -/
def assembleLive (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (free : Definition73LinePhaseConfiguration d (Free))
    (phase : PhasePoint d) : Definition73LinePhaseConfiguration d (M) :=
  (phaseSplit source wf site full kind shape d).symm (free, phase)

theorem measurable_assembleLive (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} :
    Measurable (fun pair : Definition73LinePhaseConfiguration d (Free) × PhasePoint d =>
      assembleLive source wf site full kind shape pair.1 pair.2) :=
  (phaseSplit source wf site full kind shape d).symm.measurable

theorem lineRestrict_assembleLive (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ}
    (free : Definition73LinePhaseConfiguration d (Free)) (phase : PhasePoint d) :
    lineRestrict (freeLineEmbedding source wf site full kind shape)
      (assembleLive source wf site full kind shape free phase) = free := by
  have read := (phaseSplit source wf site full kind shape d).apply_symm_apply (free, phase)
  rw [phaseSplit_apply] at read
  exact congrArg Prod.fst read

theorem assembleLive_missing (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ}
    (free : Definition73LinePhaseConfiguration d (Free)) (phase : PhasePoint d) :
    assembleLive source wf site full kind shape free phase
      (missingLine source wf site full kind shape) = phase := by
  have read := (phaseSplit source wf site full kind shape d).apply_symm_apply (free, phase)
  rw [phaseSplit_apply] at read
  exact congrArg Prod.snd read

theorem assembleLive_readback (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (top : Definition73LinePhaseConfiguration d (M)) :
    assembleLive source wf site full kind shape
      (lineRestrict (freeLineEmbedding source wf site full kind shape) top)
      (top (missingLine source wf site full kind shape)) = top := by
  have read := (phaseSplit source wf site full kind shape d).symm_apply_apply top
  rw [phaseSplit_apply] at read
  exact read

private instance phaseVolume_sigmaFinite (d : ℕ) :
    SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance lineVolume_sigmaFinite (N : RawIncidence) (d : ℕ) :
    SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d N)) := by
  change SigmaFinite (Measure.pi fun _ : N.Line => (volume : Measure (PhasePoint d)))
  exact Measure.pi.sigmaFinite _

/-- Existing finite-product volume laws, with scalar exactly one.
Only native original line volume is split; no singular law is replaced. -/
theorem measurePreserving_phaseSplit (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) :
    MeasurePreserving (phaseSplit source wf site full kind shape d)
      (volume : Measure (Definition73LinePhaseConfiguration d (M)))
      ((volume : Measure (Definition73LinePhaseConfiguration d (Free))).prod
        (volume : Measure (PhasePoint d))) := by
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : (M).Line => PhasePoint d) (lineSumEquiv source wf site full kind shape)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : (M).Line => PhasePoint d)
        (lineSumEquiv source wf site full kind shape))
  have split := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : (Free).Line ⊕ Unit => PhasePoint d)
  have pack := (MeasurePreserving.id
    (volume : Measure (Definition73LinePhaseConfiguration d (Free)))).prod
    (volume_preserving_funUnique Unit (PhasePoint d))
  exact pack.comp (split.comp reindex)

theorem measurePreserving_assembleLive (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) :
    MeasurePreserving
      (fun pair : Definition73LinePhaseConfiguration d (Free) × PhasePoint d =>
        assembleLive source wf site full kind shape pair.1 pair.2)
      ((volume : Measure (Definition73LinePhaseConfiguration d (Free))).prod
        (volume : Measure (PhasePoint d)))
      (volume : Measure (Definition73LinePhaseConfiguration d (M))) :=
  (measurePreserving_phaseSplit source wf site full kind shape d).symm
    (phaseSplit source wf site full kind shape d)

/-- SAME full original live test, with the actual missing phase outermost.
The empty free-line carrier, zero and infinite integrals are included. -/
theorem lintegral_originalLines_eq_phase_free (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ}
    {Q : Definition73LinePhaseConfiguration d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ top, Q top ∂(volume : Measure (Definition73LinePhaseConfiguration d (M)))) =
      ∫⁻ phase : PhasePoint d, ∫⁻ free : Definition73LinePhaseConfiguration d (Free),
        Q (assembleLive source wf site full kind shape free phase) := by
  have htest := hQ.comp (measurable_assembleLive source wf site full kind shape)
  calc
    _ = ∫⁻ pair, Q (assembleLive source wf site full kind shape pair.1 pair.2)
        ∂(volume : Measure (Definition73LinePhaseConfiguration d (Free))).prod
          (volume : Measure (PhasePoint d)) :=
      ((measurePreserving_assembleLive source wf site full kind shape d).lintegral_comp hQ).symm
    _ = _ := lintegral_prod_symm _ htest.aemeasurable

/-- Complete reconstructed prefix state/history. No bottom, past ordered
output, or signed clock is dropped when the single new phase is supplied. -/
def reconstructPrefix (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    Definition73LinePhaseConfiguration d (M) ×
      Definition73GrowingHistoryPrefix d (M) (Free).atomCount :=
  let top := assembleLive source wf site full kind shape
    ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
      freePath (freePresentations source wf site presentations) (Free).atomCount le_rfl history)
    phase
  (top, historyExtend (freeLineEmbedding source wf site full kind shape)
    wf.linePathWellFormed freePath (Free).atomCount top history)

theorem measurable_reconstructPrefix (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : PhasePoint d ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
        reconstructPrefix source wf site full kind shape (d := d)
          schedule presentations pair.1 pair.2) := by
  dsimp only [reconstructPrefix]
  have live := (freeSchedule source wf site schedule).measurable_definition73GrowingLivePhaseReader
    (d := d) freePath (freePresentations source wf site presentations) (Free).atomCount le_rfl
  have top : Measurable (fun pair : PhasePoint d ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
        assembleLive source wf site full kind shape
          ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
            freePath (freePresentations source wf site presentations)
            (Free).atomCount le_rfl pair.2) pair.1) :=
    (measurable_assembleLive source wf site full kind shape (d := d)).comp
      (f := fun pair : PhasePoint d ×
        Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
          ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
            freePath (freePresentations source wf site presentations)
            (Free).atomCount le_rfl pair.2, pair.1))
      ((live.comp (f := fun pair : PhasePoint d ×
        Definition73GrowingHistoryPrefix d (Free) (Free).atomCount => pair.2)
          measurable_snd).prodMk measurable_fst)
  have history := (measurable_historyExtend_joint (d := d)
    (freeLineEmbedding source wf site full kind shape)
    wf.linePathWellFormed freePath (Free).atomCount).comp
    (f := fun pair : PhasePoint d ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
        (assembleLive source wf site full kind shape
          ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
            freePath (freePresentations source wf site presentations)
            (Free).atomCount le_rfl pair.2) pair.1, pair.2))
    (top.prodMk measurable_snd)
  exact top.prodMk history

theorem reconstructPrefix_entry (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (position : Fin (Free).atomCount) :
    (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.2
      position = history.2 position := rfl

theorem reconstructPrefix_missing (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    (reconstructPrefix source wf site full kind shape schedule presentations phase history).1
      (missingLine source wf site full kind shape) = phase :=
  assembleLive_missing source wf site full kind shape _ phase

/-- The complete actual original pre-last forward source is the actual
free child's OWN full forward history source plus one native phase. The
two full joint identities and scalar-one chart prove this for arbitrary Q,
not merely product tests or tests independent of the omitted coordinate. -/
theorem lintegral_actualPrefix_joint_eq_phase_free_source (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73LinePhaseConfiguration d (M) ×
      Definition73GrowingHistoryPrefix d (M) (Free).atomCount → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ history, Q
      (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
        (Free).atomCount (free_count_le source wf site schedule last) history, history)
      ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
        (Free).atomCount (free_count_le source wf site schedule last)) =
      ∫⁻ phase : PhasePoint d,
        ∫⁻ history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount,
        Q (reconstructPrefix source wf site full kind shape (d := d)
          schedule presentations phase history)
        ∂actualPrefixMeasure (d := d) (freeSchedule source wf site schedule) freePath
          (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl := by
  let embedding := freeLineEmbedding source wf site full kind shape
  let freeKernel := backwardPrefixKernel (d := d) (freeSchedule source wf site schedule)
    freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : IsSFiniteKernel freeKernel := isSFiniteKernel_backwardPrefixKernel
    (freeSchedule source wf site schedule) freePath
    (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  let originalKernel := freeKernel.comap (lineRestrict embedding)
    (measurable_lineRestrict embedding)
  let test : Definition73LinePhaseConfiguration d (M) ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount → ℝ≥0∞ := fun pair =>
    Q (pair.1, historyExtend embedding wf.linePathWellFormed freePath
      (Free).atomCount pair.1 pair.2)
  have htest : Measurable test := hQ.comp
    (measurable_fst.prodMk
      (measurable_historyExtend_joint embedding wf.linePathWellFormed freePath (Free).atomCount))
  let profile : Definition73LinePhaseConfiguration d (M) → ℝ≥0∞ := fun top =>
    ∫⁻ history, test (top, history) ∂originalKernel top
  have hprofile : Measurable profile :=
    htest.lintegral_kernel_prod_right' (κ := originalKernel)
  calc
    _ = ∫⁻ top : Definition73LinePhaseConfiguration d (M),
        ∫⁻ history, test (top, history) ∂freeKernel (lineRestrict embedding top) :=
      lintegral_actualPrefix_joint_eq_free_backward source wf site full kind shape
        schedule last presentations hd he hQ
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ free : Definition73LinePhaseConfiguration d (Free),
        ∫⁻ history,
          Q (assembleLive source wf site full kind shape free phase,
            historyExtend embedding wf.linePathWellFormed freePath (Free).atomCount
              (assembleLive source wf site full kind shape free phase) history)
          ∂freeKernel free := by
      have split := lintegral_originalLines_eq_phase_free source wf site full kind shape hprofile
      simpa only [profile, test, originalKernel, Kernel.comap_apply,
        embedding, lineRestrict_assembleLive] using split
    _ = _ := by
      apply lintegral_congr
      intro phase
      let assemble : Definition73LinePhaseConfiguration d (Free) ×
          Definition73GrowingHistoryPrefix d (Free) (Free).atomCount →
            Definition73LinePhaseConfiguration d (M) := fun pair =>
        assembleLive source wf site full kind shape pair.1 phase
      have hassemble : Measurable assemble :=
        (measurable_assembleLive source wf site full kind shape).comp
          (f := fun pair : Definition73LinePhaseConfiguration d (Free) ×
            Definition73GrowingHistoryPrefix d (Free) (Free).atomCount => (pair.1, phase))
          (measurable_fst.prodMk measurable_const)
      let freeTest : Definition73LinePhaseConfiguration d (Free) ×
          Definition73GrowingHistoryPrefix d (Free) (Free).atomCount → ℝ≥0∞ := fun pair =>
        Q (assemble pair, historyExtend embedding wf.linePathWellFormed freePath
          (Free).atomCount (assemble pair) pair.2)
      have hfreeTest : Measurable freeTest := hQ.comp
        (f := fun pair : Definition73LinePhaseConfiguration d (Free) ×
          Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
            (assemble pair, historyExtend embedding wf.linePathWellFormed freePath
              (Free).atomCount (assemble pair) pair.2))
        (hassemble.prodMk
          ((measurable_historyExtend_joint embedding wf.linePathWellFormed freePath
            (Free).atomCount).comp
            (f := fun pair : Definition73LinePhaseConfiguration d (Free) ×
              Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
                (assemble pair, pair.2)) (hassemble.prodMk measurable_snd)))
      have graph : Measurable
          (fun history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
            ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
              freePath (freePresentations source wf site presentations) (Free).atomCount le_rfl
              history, history)) :=
        ((freeSchedule source wf site schedule).measurable_definition73GrowingLivePhaseReader
          freePath (freePresentations source wf site presentations) (Free).atomCount le_rfl).prodMk
            measurable_id
      calc
        _ = ∫⁻ pair, freeTest pair ∂((volume : Measure
            (Definition73LinePhaseConfiguration d (Free))) ⊗ₘ freeKernel) :=
          (Measure.lintegral_compProd hfreeTest).symm
        _ = ∫⁻ pair, freeTest pair
            ∂(actualPrefixMeasure (freeSchedule source wf site schedule) freePath
              (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl).map
              (fun history =>
                ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
                  freePath (freePresentations source wf site presentations)
                  (Free).atomCount le_rfl history, history)) := by
          rw [actualPrefixMeasure_joint_eq_backwardPrefixKernel
            (freeSchedule source wf site schedule) freePath
            (freePresentations source wf site presentations) hd he (Free).atomCount le_rfl]
        _ = _ := lintegral_map hfreeTest graph

end

end Boltzmann.Molecule.ActualNormalCPhaseSplit
