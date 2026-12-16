module

public import Boltzmann.Estimates.Prop1217ActualNativeRestKernel

/-!
# Actual Three source as a native kernel followed by its genuine rest kernel

The actual whole-Three copy chooses one of its literal fixed-bottom or
fixed-top native kernels. It is S-finite and has genuine contact at EVERY
anchor. The original joint source is its exact composition with the
constructed native rest kernel, retaining all original and native state
coordinates in the SAME measurable test. All choices precede that test.

The normalization scalars and spectator volume are explicit. The rest is
the actual correlated original conditional law; no identification with an
independent fixed-tail source or completed global estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualCutTreeRegularContact ActualNonownerNativeCopyFactor
open BackwardPrefixSuccessor FixedTopLiveLineSurface FixedTopContactSupport
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem bottom_contact {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedBottomPhase d M) :
    ∀ᵐ state ∂retainedFixedBottomKernel schedule p epsilon fixed,
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon := by
  have hregular : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom => (p atom).measurableSet_definition73RegularContactStateSet epsilon
  have hbad : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ¬ ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := hregular.compl
  rw [ae_iff, retainedFixedBottomKernel_apply schedule p epsilon fixed hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact Filter.Eventually.of_forall fun other =>
    ae_iff.mp (schedule.ae_definition73RawBottomBoundaryKernel_contact path p epsilon
      ((bottomSplit d M).symm (fixed, other)))

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (terminal : TerminalComponent tree)

local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "Native" => Definition73AllEdgeRealAssociatedVariables d N
local notation "nativePath" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)
local notation "nativeSchedule" =>
  RawIncidence.ParentAcyclic.definition73AtomLinearization
    (MoleculeData.WellFormed.parentAcyclic (terminalWellFormed tree terminal))
local notation "read" => fun original : State => terminalState tree d
  (definition73RestrictFixedPhase d data.incidence (Prod.fst original))
  (definition73RestrictStarPhase d data.incidence (Prod.fst original), Prod.snd original) terminal

/-- A true native-kernel/full-rest decomposition of the actual original
joint source for this copied whole-Three terminal. Both source kernels
are constructed before Q; the native fixed carrier and side stay literal. -/
theorem q1217_actual_three_kernel_source
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : (N).PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ (atom : (N).Atom) (nativeP : (N).Definition73AtomBranchPresentationFamily)
      (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
      (source : Kernel (PhasePoint d) Native),
      (N).atomCount = 1 ∧ (∀ other : (N).Atom, other = atom) ∧ (N).atomKind atom = .O ∧
      (∀ edge : (N).Edge, edge ∈ (N).fixedEndEdges ↔ edge = (nativeFixed tree terminal copy).val) ∧
      Direct (terminalPresentations tree chosen terminal atom) (nativeP atom) ∧
      IsSFiniteKernel source ∧
      (∀ anchor : PhasePoint d, ∀ᵐ native ∂source anchor,
        ∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon) ∧
      (((nativeFixed tree terminal copy).val = (nativeP atom).bottomEdgeAtSlot 0 ∧
        (nativeStar tree terminal copy).val = (nativeP atom).topEdgeAtSlot 0 ∧
        ∀ anchor, source anchor = retainedFixedBottomKernel nativeSchedule nativeP epsilon
          (fun _ => anchor)) ∨
       ((nativeFixed tree terminal copy).val = (nativeP atom).topEdgeAtSlot 0 ∧
        (nativeStar tree terminal copy).val = (nativeP atom).bottomEdgeAtSlot 0 ∧
        ∀ anchor, source anchor = retainedFixedTopKernel nativeSchedule nativePath nativeP epsilon
          (fun _ => anchor))) ∧
      IsSFiniteKernel (q1217ActualNativeRestKernel (d := d)
        tree schedule terminal atom chosen nativeP epsilon) ∧
      let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
      let owners := actualBottomOwnerPair schedule chosen index
      ∀ (Q : State × Native → ℝ≥0∞), Measurable Q →
        (∫⁻ original, Q (original, read original)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ spectators : Spectators d owners.2 owners.1,
          ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
              ∫⁻ native, ∫⁻ original, Q (original, native)
                ∂q1217ActualNativeRestKernel tree schedule terminal atom chosen nativeP epsilon
                  (spectators, native) ∂source anchor) := by
  obtain ⟨atom, nativeP, chosen, one, onlyAtom, kind, fixedCarrier, direct, alternatives⟩ :=
    q1217_actual_three_native_joint_source tree schedule terminal presentations shape copy hd he
  rcases alternatives with ⟨fixedSide, starSide, law⟩ | ⟨fixedSide, starSide, law⟩
  · let source : Kernel (PhasePoint d) Native :=
      (retainedFixedBottomKernel nativeSchedule nativeP epsilon).comap
        (fun anchor => fun _ => anchor) (by fun_prop)
    letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) nativeSchedule nativeP epsilon
    have finite : IsSFiniteKernel source := by dsimp only [source]; infer_instance
    have contact (anchor : PhasePoint d) : ∀ᵐ native ∂source anchor,
        ∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon :=
      bottom_contact nativeSchedule nativePath nativeP epsilon (fun _ => anchor)
    refine ⟨atom, nativeP, chosen, source, one, onlyAtom, kind, fixedCarrier, direct, finite,
      contact, Or.inl ⟨fixedSide, starSide, fun _ => rfl⟩,
      q1217_actual_native_rest_kernel_sfinite tree schedule terminal atom chosen nativeP epsilon, ?_⟩
    intro index owners Q hQ
    rw [law Q hQ]
    apply lintegral_congr
    intro spectators
    apply lintegral_congr
    intro anchor
    apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) * value))
    apply lintegral_congr_ae
    filter_upwards [contact anchor] with native regular
    exact q1217_actual_native_rest_kernel_lintegral tree schedule terminal atom chosen nativeP
      kind epsilon spectators native regular hQ
  · let source : Kernel (PhasePoint d) Native :=
      (retainedFixedTopKernel nativeSchedule nativePath nativeP epsilon).comap
        (fun anchor => fun _ => anchor) (by fun_prop)
    letI := isSFiniteKernel_retainedFixedTopKernel (d := d) nativeSchedule nativePath nativeP epsilon
    have finite : IsSFiniteKernel source := by dsimp only [source]; infer_instance
    have contact (anchor : PhasePoint d) : ∀ᵐ native ∂source anchor,
        ∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon :=
      retainedFixedTopKernel_ae_contact nativeSchedule nativePath nativeP he (fun _ => anchor)
    refine ⟨atom, nativeP, chosen, source, one, onlyAtom, kind, fixedCarrier, direct, finite,
      contact, Or.inr ⟨fixedSide, starSide, fun _ => rfl⟩,
      q1217_actual_native_rest_kernel_sfinite tree schedule terminal atom chosen nativeP epsilon, ?_⟩
    intro index owners Q hQ
    rw [law Q hQ]
    apply lintegral_congr
    intro spectators
    apply lintegral_congr
    intro anchor
    apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) * value))
    apply lintegral_congr_ae
    filter_upwards [contact anchor] with native regular
    exact q1217_actual_native_rest_kernel_lintegral tree schedule terminal atom chosen nativeP
      kind epsilon spectators native regular hQ

end

end Boltzmann.HardSphere
