module

public import Boltzmann.Molecule.ActualNativeOneFixedOInsertion
public import Boltzmann.Molecule.ActualOneFixedOPresentation
public import Boltzmann.Molecule.ActualAnchoredOAngularSource

/-!
# Actual whole-{3} copy: the original source contains its native O operator

The original all-edge source and SAME measurable Q are retained. Actual
whole-{3} geometry plus the nonowner copy determine the sole O atom and
the exact nativeFixed/nativeStar pair, on either side. The chosen global
presentation is lifted from that actual fixed-first terminal presentation
before choosing Q. It changes no original source measure.

The remaining weight is literally the original backward prefix and full
suffix tested by Q of the complete original-state decoder. Measurability,
the velocity/time/sphere Tonelli permutation, and the bottom/top application
premises are proved, not assumed. E_native and epsilon^(d-1) stay explicit;
the original E_M can multiply the entire equality for a literal associated
integral. A constant one-point fixed tuple is exactly the unique native
fixed carrier, not an omitted boundary variable.

This inserts one actual terminal native O operator with its coupled rest.
It is not a product of independent terminal kernels or full P8.18.
Ignored uncompiled prototype; ROOT alone compiles and promotes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThreeNativeOConsumer

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualNonownerNativeCopyFactor
open ActualOneFixedOPresentation ActualAnchoredOAngularSource ActualNativeOneFixedOInsertion
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf)
  (schedule : data.incidence.Definition73AtomLinearization)
  (terminal : TerminalComponent tree)

local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "nativePath" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)
local notation "nativeSchedule" =>
  RawIncidence.ParentAcyclic.definition73AtomLinearization
    (MoleculeData.WellFormed.parentAcyclic (terminalWellFormed tree terminal))

/-- Literal full original past/suffix weight used by the actual consumer.
The final history decoder retains every original edge and clock in Q. -/
def wholeSourceRest (atom : (N).Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule chosen
        (schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)))).2
      (actualBottomOwnerPair schedule chosen
        (schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)))).1)
    (Q : State → ℝ≥0∞) : Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
  let index := schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
  let start := Fin.val index + 1
  let remaining := data.incidence.atomCount - start
  let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence)
    start (Nat.succ_le_of_lt (Fin.isLt index))).trans
      (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
  actualOJointRest schedule wf.linePathWellFormed chosen index epsilon
    remaining (by have := Fin.isLt index; omega) spectators 0
    (fun point => Q (D point.2.2))

private theorem measurable_wholeSourceRest (atom : (N).Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule chosen
        (schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)))).2
      (actualBottomOwnerPair schedule chosen
        (schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)))).1)
    {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (wholeSourceRest tree schedule terminal atom chosen epsilon spectators Q) := by
  let index := schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
  let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence)
    (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index))).trans
      (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
  exact measurable_actualOJointRest schedule wf.linePathWellFormed chosen index epsilon
    (data.incidence.atomCount - (Fin.val index + 1)) (by have := Fin.isLt index; omega)
    spectators 0 ((hQ.comp D.measurable).comp (measurable_snd.comp measurable_snd))

private theorem angular_order
    (epsilon : ℝ) (anchor : PhasePoint d)
    {R : Definition73LocalPhaseTimeOutput d → ℝ≥0∞} (hR : Measurable R) :
    (∫⁻ velocity : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        let partner : PhasePoint d :=
          (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
        ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          R ((anchor, partner), time)
        ∂HardSphere.collisionSphereMeasure d) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let partner : PhasePoint d :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            R ((anchor, partner), time)
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let F : Velocity d × (ℝ × HardSphere.CollisionNormal d) → ℝ≥0∞ := fun point =>
    ENNReal.ofReal (-min (⟪anchor.2 - point.1, (point.2.2 : Velocity d)⟫_ℝ) 0) *
      R ((anchor,
        (anchor.1 + point.2.1 • (anchor.2 - point.1) -
          epsilon • (point.2.2 : Velocity d), point.1)), point.2.1)
  have hF : Measurable F := by
    apply Measurable.mul
    · fun_prop
    · apply hR.comp
      fun_prop
  have hright : Measurable (fun point : ℝ × HardSphere.CollisionNormal d =>
      ∫⁻ velocity : Velocity d, F (velocity, point)) := hF.lintegral_prod_left'
  change (∫⁻ velocity : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
    ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          F (velocity, (time, omega)) ∂volume ∂HardSphere.collisionSphereMeasure d
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ point : ℝ × HardSphere.CollisionNormal d,
        F (velocity, point) ∂(volume.prod (HardSphere.collisionSphereMeasure d)) := by
      apply lintegral_congr
      intro velocity
      exact (lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ point : ℝ × HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (velocity, point) ∂volume ∂(volume.prod (HardSphere.collisionSphereMeasure d)) :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := lintegral_prod _ hright.aemeasurable

/-- The actual original joint source, with its SAME arbitrary measurable
all-edge test, contains the native one-fixed O kernel of this real whole-{3}
terminal copy. Every shape/orientation premise is internally produced.
The test is quantified AFTER the actual presentations have been chosen. -/
theorem exists_originalSource_eq_native_oneFixed_O
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : (N).PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ (atom : (N).Atom) (native : (N).Definition73AtomBranchPresentationFamily)
      (chosen : data.incidence.Definition73AtomBranchPresentationFamily),
      (N).atomCount = 1 ∧ (∀ other : (N).Atom, other = atom) ∧ (N).atomKind atom = .O ∧
      (∀ edge : (N).Edge, edge ∈ (N).fixedEndEdges ↔ edge = (nativeFixed tree terminal copy).val) ∧
      Direct (terminalPresentations tree chosen terminal atom) (native atom) ∧
      let index := schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
      let owners := actualBottomOwnerPair schedule chosen index
      ((nativeFixed tree terminal copy).val = (native atom).bottomEdgeAtSlot 0 ∧
        (nativeStar tree terminal copy).val = (native atom).topEdgeAtSlot 0 ∧
        ∀ (Q : State → ℝ≥0∞), Measurable Q →
          (∫⁻ source, Q source
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
            ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
              (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
                ∫⁻ state, wholeSourceRest tree schedule terminal atom chosen epsilon spectators Q
                    ((native atom).kernelOutputCoordinates state)
                  ∂(RetainedFixedBottomDisintegration.retainedFixedBottomKernel
                    nativeSchedule native epsilon (fun _ => anchor)))) ∨
      ((nativeFixed tree terminal copy).val = (native atom).topEdgeAtSlot 0 ∧
        (nativeStar tree terminal copy).val = (native atom).bottomEdgeAtSlot 0 ∧
        ∀ (Q : State → ℝ≥0∞), Measurable Q →
          (∫⁻ source, Q source
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
            ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
              (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
                ∫⁻ state, wholeSourceRest tree schedule terminal atom chosen epsilon spectators Q
                    ((native atom).kernelOutputCoordinates state)
                  ∂(RetainedFixedTopDisintegration.retainedFixedTopKernel
                    nativeSchedule nativePath native epsilon (fun _ => anchor)))) := by
  obtain ⟨atom, native, side, one, onlyAtom, kind, fixedCarrier, fixedSlot, starSlot,
    bottomShape, topShape, _comparison⟩ :=
    exists_native_oneFixed_O_presentation tree terminal shape copy
      (terminalPresentations tree presentations terminal)
  obtain ⟨chosen, direct, angular⟩ :=
    exists_lintegral_terminal_observation_eq_anchored_O_angular tree schedule presentations
      terminal atom (native atom) kind hd he
  refine ⟨atom, native, chosen, one, onlyAtom, kind, fixedCarrier, direct, ?_⟩
  let index := schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
  let start := Fin.val index + 1
  let remaining := data.incidence.atomCount - start
  have bound : start + remaining ≤ data.incidence.atomCount := by
    have := Fin.isLt index
    dsimp only [start, remaining]
    omega
  let owners := actualBottomOwnerPair schedule chosen index
  let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence)
    start (Nat.succ_le_of_lt (Fin.isLt index))).trans
      (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
  have originalAngular (Q : State → ℝ≥0∞) (hQ : Measurable Q) :
      (∫⁻ source, Q source
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
        ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d,
          ENNReal.ofReal (epsilon ^ (d - 1)) *
            ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
              let partner : PhasePoint d :=
                (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
              ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
                wholeSourceRest tree schedule terminal atom chosen epsilon spectators Q
                  ((anchor, partner), time)
              ∂HardSphere.collisionSphereMeasure d := by
    have source := angular (fun point => Q point.1) (hQ.comp measurable_fst)
    simpa only [wholeSourceRest, actualOJointRest, orientOutput, ite_eq_left rfl, ite_true,
      index, start, remaining, owners, D] using source
  cases side with
  | bottom =>
      simp only [ite_true] at fixedSlot starSlot
      refine Or.inl ⟨fixedSlot, starSlot, ?_⟩
      intro Q hQ
      rw [originalAngular Q hQ]
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro anchor
      rw [angular_order epsilon anchor
        (measurable_wholeSourceRest tree schedule terminal atom chosen epsilon spectators hQ)]
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      let nativeIndex : Fin (N).atomCount := Fin.cast one.symm (0 : Fin 1)
      have atAtom (j : Fin (N).atomCount) : (nativeSchedule).atomAt j = atom := onlyAtom _
      have bottomNative : ∀ edge : (N).Edge, (N).IsBottomEnd edge ↔
          edge = (native ((nativeSchedule).atomAt nativeIndex)).bottomEdgeAtSlot 0 ∨
            edge = (native ((nativeSchedule).atomAt nativeIndex)).bottomEdgeAtSlot 1 := by
        rw [atAtom]
        exact bottomShape
      have fixedNative : ∀ edge : (N).Edge, edge ∈ (N).fixedEndEdges ↔
          edge = (native ((nativeSchedule).atomAt nativeIndex)).bottomEdgeAtSlot 0 := by
        intro edge
        rw [fixedCarrier, fixedSlot, atAtom]
      have kindNative : (N).atomKind ((nativeSchedule).atomAt nativeIndex) = .O := by
        rw [atAtom]
        exact kind
      have insertion := lintegral_actualRest_nativeBottom_O
        schedule wf.linePathWellFormed chosen index nativeSchedule nativePath native
        one bottomNative fixedNative kindNative hd he
        (fun _ => anchor) remaining bound spectators 0
        ((hQ.comp D.measurable).comp (measurable_snd.comp measurable_snd))
      dsimp only at insertion
      rw [atAtom] at insertion
      simpa only [wholeSourceRest, index, start, remaining, D,
        Function.comp_def] using insertion.symm
  | top =>
      simp only [reduceCtorEq, ite_false] at fixedSlot starSlot
      refine Or.inr ⟨fixedSlot, starSlot, ?_⟩
      intro Q hQ
      rw [originalAngular Q hQ]
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro anchor
      rw [angular_order epsilon anchor
        (measurable_wholeSourceRest tree schedule terminal atom chosen epsilon spectators hQ)]
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      let nativeIndex : Fin (N).atomCount := ⟨0, by omega⟩
      have atAtom (j : Fin (N).atomCount) : (nativeSchedule).atomAt j = atom := onlyAtom _
      have topNative : ∀ edge : (N).Edge, (N).IsTopEnd edge ↔
          edge = (native ((nativeSchedule).atomAt nativeIndex)).topEdgeAtSlot 0 ∨
            edge = (native ((nativeSchedule).atomAt nativeIndex)).topEdgeAtSlot 1 := by
        rw [atAtom]
        exact topShape
      have fixedNative : ∀ edge : (N).Edge, edge ∈ (N).fixedEndEdges ↔
          edge = (native ((nativeSchedule).atomAt nativeIndex)).topEdgeAtSlot 0 := by
        intro edge
        rw [fixedCarrier, fixedSlot, atAtom]
      have kindNative : (N).atomKind ((nativeSchedule).atomAt nativeIndex) = .O := by
        rw [atAtom]
        exact kind
      have insertion := lintegral_actualRest_nativeTop_O
        schedule wf.linePathWellFormed chosen index nativeSchedule nativePath native
        one topNative fixedNative kindNative hd he
        (fun _ => anchor) remaining bound spectators 0
        ((hQ.comp D.measurable).comp (measurable_snd.comp measurable_snd))
      dsimp only at insertion
      rw [atAtom] at insertion
      simpa only [wholeSourceRest, index, start, remaining, D,
        Function.comp_def] using insertion.symm

end

end Boltzmann.Molecule.ActualThreeNativeOConsumer
