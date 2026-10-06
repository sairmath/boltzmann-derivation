module

public import Boltzmann.Molecule.ActualMixedNormalAngularPrefix
public import Boltzmann.Molecule.ActualTopCJointNativeSource
public import Boltzmann.Molecule.ActualBottomCJointNativeSource

/-!
# The kept normal-C step in an actual mixed selected word

The existing top/bottom native retained law is comapped by the CURRENT
actual free state's copied boundary. Its product with that same free state
is mapped by the existing complete original-state recovery. This is the
missing C analogue of the existing O native step, not a new source law.
The genuine joint source producer proves its exact source identity.

The geometric first/last choice is supplied before dimension/epsilon/test
and is already constructible from normal-C geometry. No analytic law,
matching, support, unit mass or continuation measurability is assumed.
This step serves the kept-C constructor of finite mixed selection; it is
not itself a complete selection sequence or a claim of (9.66) closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCRecoveredStep

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open RetainedFixedTopDisintegration ActualNativeFreeSpine
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCNativeState
open ActualNormalCFreeReadback ActualTopCCopiedAnchor
open ActualMixedNormalAngularPrefix
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

private def copiedNative
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d (A).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (B).incidence) :=
  let family := nativePresentations source wf site full kind shape (canonicalFamily wf)
  match geometry with
  | .inl _ =>
      (retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule source wf site)
        (bwf).linePathWellFormed family epsilon).comap
        (copiedTop source wf site full)
        (ActualTopCNativeAngular.measurable_copiedTop source wf site full)
  | .inr _ =>
      (retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule source wf site)
        family epsilon).comap
        (copiedBottom source wf site full)
        (ActualNormalCNativeAngular.measurable_copiedBottom source wf site full)

private instance sFinite_copiedNative
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (copiedNative source wf site full kind shape geometry d epsilon) := by
  cases geometry with
  | inl first =>
      letI := isSFiniteKernel_retainedFixedTopKernel (d := d)
        (ActualTopCFixedState.nativeSchedule source wf site) (bwf).linePathWellFormed
        (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
      unfold copiedNative
      infer_instance
  | inr last =>
      letI := isSFiniteKernel_retainedFixedBottomKernel (d := d)
        (ActualNormalCNativeSource.nativeSchedule source wf site)
        (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
      unfold copiedNative
      infer_instance

/-- The actual native retained C law at its CURRENT copied fixed tuple,
followed by the complete original cut-pair recovery, including real clocks. -/
def stepKernel
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d (A).incidence)
      (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
  ((Kernel.id : Kernel (Definition73AllEdgeRealAssociatedVariables d (A).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (A).incidence)).prod
    (copiedNative source wf site full kind shape geometry d epsilon)).map
      (recoverOriginalCutPair source wf S d)

/-- S-finiteness follows from the independently defined native law,
not from any finite or normalized mass assumption. -/
instance isSFiniteKernel_stepKernel
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (stepKernel source wf site full kind shape geometry d epsilon) := by
  unfold stepKernel
  infer_instance

private theorem lintegral_step
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ output, Q output ∂stepKernel source wf site full kind shape geometry d epsilon state) =
      ∫⁻ child, Q (recoverOriginalCutPair source wf S d (state, child))
        ∂copiedNative source wf site full kind shape geometry d epsilon state := by
  unfold stepKernel
  rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d) state hQ]
  exact Kernel.lintegral_id_prod
    (hQ.comp (measurable_recoverOriginalCutPair source wf S d)) _ state

/-- The genuine joint original source equals this actual kept-C kernel
after the SAME actual free source. Both complete arguments of Q survive. -/
theorem lintegral_original_joint_eq_free_step
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
      Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ original, Q (actualFreeReader source wf site original, original)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, ∫⁻ output, Q (state, output)
        ∂stepKernel source wf site full kind shape geometry d epsilon state
        ∂actualSource A awf d epsilon := by
  have read (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
    lintegral_step source wf site full kind shape geometry d epsilon state
      (hQ.comp (f := fun output => (state, output)) (measurable_const.prodMk measurable_id))
  simp only [Function.comp_def] at read
  simp_rw [read]
  cases geometry with
  | inl first =>
      have law := ActualTopCJointNativeSource.lintegral_original_joint_eq_free_retained
        source wf site full kind shape first.val first.property (canonicalFamily wf)
        schedule presentations hd he hQ
      rw [(freeSchedule source wf site first.val).definition73ScheduledRegularJointMeasure_eq_of_choices
        (canonicalSchedule awf) (awf).linePathWellFormed
        (freePresentations source wf site
          (chosenPresentations source wf site full kind shape (canonicalFamily wf)))
        (canonicalFamily awf) epsilon] at law
      simpa only [copiedNative, Kernel.comap_apply, actualSource] using law
  | inr last =>
      have law := ReviewerP818BottomCClosureJointNative.lintegral_original_joint_eq_free_retained
        source wf site full kind shape last.val last.property (canonicalFamily wf)
        schedule presentations hd he hQ
      rw [(freeSchedule source wf site last.val).definition73ScheduledRegularJointMeasure_eq_of_choices
        (canonicalSchedule awf) (awf).linePathWellFormed
        (freePresentations source wf site
          (chosenPresentations source wf site full kind shape (canonicalFamily wf)))
        (canonicalFamily awf) epsilon] at law
      simpa only [copiedNative, Kernel.comap_apply, actualSource] using law

/-- The exact marginal source used by induction through a kept C step.
It is derived from the proved joint law, not supplied as a step premise. -/
theorem lintegral_original_eq_free_step
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ original, Q original
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, ∫⁻ output, Q output
        ∂stepKernel source wf site full kind shape geometry d epsilon state
        ∂actualSource A awf d epsilon :=
  lintegral_original_joint_eq_free_step source wf site full kind shape geometry
    schedule presentations hd he (hQ.comp measurable_snd)

end

end Boltzmann.Molecule.ActualNormalCRecoveredStep
