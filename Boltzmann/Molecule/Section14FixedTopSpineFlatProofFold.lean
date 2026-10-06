module

public import Boltzmann.Molecule.Section14SelectedNativeIntegration
public import Boltzmann.Molecule.Definition818ActualTerminalExecutionOrder
public import Boltzmann.Molecule.ActualRetainedCutCoordinateBridge
public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedStatement
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Flattening a sided spine, I: the cut-tree fold and one peel step (node B4f)

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7) and the tree induction of
Proposition 8.18 (printed pp. 72--74), for the sided spines of Section 14.3
Point 5 (printed pp. 176--177).

At an actual cut, the ordered integral
`Section14SelectedNativeIntegration.orderedIntegral` of the terminal laws in the
terminal execution order splits into the free child's own ordered integral at
its inherited fixed tuple, followed, at each complete free input, by the fixed
child's own ordered integral at the copied boundary of THAT free input
(`orderedIntegral_cut`). The final glued state is the recovery of the two
children's glued states (`originalState_cut_join`), and the copied boundary of
the free child's glued state is the fixed child's inherited tuple
(`copiedBoundaryAt_originalState`).

`topStep_flat`: if the free child's kernel is flat and the fixed child's ordered
integral is its kernel (both at EVERY tuple, test and input), then the genuine
cut step `topStepKernel` is flat. No step law and no estimate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopSpineFlatProof

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalBoundaryCausality Section14SelectedNativeIntegration
open ActualTerminalExecutionOrder GeneralCutFreeFixedParameters GeneralCutRawStateRecovery
open NonfullFixedCoordinateTransfer
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutAnchoredIntegral MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOutputNormalization
open MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

/-! ## Function updates on a sum-indexed dependent function -/

theorem update_sum_inl_inl {α β : Type*} {γ : α ⊕ β → Sort*} {instS : DecidableEq (α ⊕ β)}
    {instA : DecidableEq α} (f : ∀ x, γ x) (a a' : α) (v : γ (Sum.inl a)) :
    @Function.update _ _ instS f (Sum.inl a) v (Sum.inl a') =
      @Function.update _ _ instA (fun x => f (Sum.inl x)) a v a' := by
  letI := instS
  letI := instA
  by_cases same : a' = a
  · subst same
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (fun equal => same (Sum.inl_injective equal)),
      Function.update_of_ne same]

theorem update_sum_inr_inr {α β : Type*} {γ : α ⊕ β → Sort*} {instS : DecidableEq (α ⊕ β)}
    {instB : DecidableEq β} (f : ∀ x, γ x) (b b' : β) (v : γ (Sum.inr b)) :
    @Function.update _ _ instS f (Sum.inr b) v (Sum.inr b') =
      @Function.update _ _ instB (fun x => f (Sum.inr x)) b v b' := by
  letI := instS
  letI := instB
  by_cases same : b' = b
  · subst same
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (fun equal => same (Sum.inr_injective equal)),
      Function.update_of_ne same]

theorem update_sum_inl_inr {α β : Type*} {γ : α ⊕ β → Sort*} {instS : DecidableEq (α ⊕ β)}
    (f : ∀ x, γ x) (a : α) (b : β) (v : γ (Sum.inl a)) :
    @Function.update _ _ instS f (Sum.inl a) v (Sum.inr b) = f (Sum.inr b) := by
  letI := instS
  exact Function.update_of_ne Sum.inr_ne_inl _ _

theorem update_sum_inr_inl {α β : Type*} {γ : α ⊕ β → Sort*} {instS : DecidableEq (α ⊕ β)}
    (f : ∀ x, γ x) (b : β) (a : α) (v : γ (Sum.inr b)) :
    @Function.update _ _ instS f (Sum.inr b) v (Sum.inl a) = f (Sum.inl a) := by
  letI := instS
  exact Function.update_of_ne Sum.inl_ne_inr _ _

section Cut

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixedT : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false)) (d : ℕ)

/-- The joined terminal inputs of a cut: free terminals first, fixed terminals second. -/
def joinInputs (fi : Inputs free d) (ri : Inputs fixedT d) :
    Inputs (CutTree.cut selection free fixedT) d :=
  fun terminal => match terminal with
    | .inl part => fi part
    | .inr part => ri part

theorem joinInputs_split (inputs : Inputs (CutTree.cut selection free fixedT) d) :
    joinInputs selection free fixedT d (fun part => inputs (.inl part))
      (fun part => inputs (.inr part)) = inputs := by
  funext terminal
  cases terminal <;> rfl

theorem update_joinInputs_inl (fi : Inputs free d) (ri : Inputs fixedT d)
    (terminal : TerminalComponent free)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData free terminal).incidence) :
    update (CutTree.cut selection free fixedT) d (joinInputs selection free fixedT d fi ri)
        (.inl terminal) state =
      joinInputs selection free fixedT d (update free d fi terminal state) ri := by
  funext part
  cases part with
  | inl part => exact update_sum_inl_inl (joinInputs selection free fixedT d fi ri) terminal part _
  | inr part => exact update_sum_inl_inr (joinInputs selection free fixedT d fi ri) terminal part _

theorem update_joinInputs_inr (fi : Inputs free d) (ri : Inputs fixedT d)
    (terminal : TerminalComponent fixedT)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData fixedT terminal).incidence) :
    update (CutTree.cut selection free fixedT) d (joinInputs selection free fixedT d fi ri)
        (.inr terminal) state =
      joinInputs selection free fixedT d fi (update fixedT d ri terminal state) := by
  funext part
  cases part with
  | inl part => exact update_sum_inr_inl (joinInputs selection free fixedT d fi ri) terminal part _
  | inr part => exact update_sum_inr_inr (joinInputs selection free fixedT d fi ri) terminal part _

end Cut

section Blocks

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixedT : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false)) (d : ℕ) (epsilon : ℝ)
  (source : (terminal : TerminalComponent (CutTree.cut selection free fixedT)) →
    Kernel (Definition73FixedPhaseConfiguration d
        (terminalData (CutTree.cut selection free fixedT) terminal).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (terminalData (CutTree.cut selection free fixedT) terminal).incidence))
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)

/-- The free block of a cut: the free child's own fold at the inherited fixed tuple,
with the fixed-child inputs frozen. -/
theorem foldr_map_inl (order : List (TerminalComponent free))
    (F : Inputs (CutTree.cut selection free fixedT) d → ℝ≥0∞) (fi : Inputs free d)
    (ri : Inputs fixedT d) :
    List.foldr (normalizedStep (CutTree.cut selection free fixedT) d id epsilon source fixed) F
        (order.map Sum.inl) (joinInputs selection free fixedT d fi ri) =
      order.foldr (normalizedStep free d id epsilon (fun terminal => source (.inl terminal))
          (generalCutFreeFixedParameters data wf selection d fixed))
        (fun current => F (joinInputs selection free fixedT d current ri)) fi := by
  induction order generalizing fi with
  | nil => rfl
  | cons terminal rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      unfold normalizedStep
      congr 1
      apply lintegral_congr
      intro state
      calc List.foldr
            (normalizedStep (CutTree.cut selection free fixedT) d id epsilon source fixed) F
            (rest.map Sum.inl)
            (update (CutTree.cut selection free fixedT) d (joinInputs selection free fixedT d fi ri)
              (Sum.inl terminal) state) =
          List.foldr
            (normalizedStep (CutTree.cut selection free fixedT) d id epsilon source fixed) F
            (rest.map Sum.inl)
            (joinInputs selection free fixedT d (update free d fi terminal state) ri) := by
            rw [update_joinInputs_inl]
        _ = _ := ih _

/-- The fixed block of a cut: the fixed child's own fold at the copied boundary
of the SAME complete free input, with the free inputs frozen. -/
theorem foldr_map_inr (order : List (TerminalComponent fixedT))
    (F : Inputs (CutTree.cut selection free fixedT) d → ℝ≥0∞) (fi : Inputs free d)
    (ri : Inputs fixedT d) :
    List.foldr (normalizedStep (CutTree.cut selection free fixedT) d id epsilon source fixed) F
        (order.map Sum.inr) (joinInputs selection free fixedT d fi ri) =
      order.foldr (normalizedStep fixedT d id epsilon (fun terminal => source (.inr terminal))
          (generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d fixed
              ((terminalMeasurableEquiv free d).symm fi))))
        (fun current => F (joinInputs selection free fixedT d fi current)) ri := by
  induction order generalizing ri with
  | nil => rfl
  | cons terminal rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      unfold normalizedStep
      congr 1
      apply lintegral_congr
      intro state
      calc List.foldr
            (normalizedStep (CutTree.cut selection free fixedT) d id epsilon source fixed) F
            (rest.map Sum.inr)
            (update (CutTree.cut selection free fixedT) d (joinInputs selection free fixedT d fi ri)
              (Sum.inr terminal) state) =
          List.foldr
            (normalizedStep (CutTree.cut selection free fixedT) d id epsilon source fixed) F
            (rest.map Sum.inr)
            (joinInputs selection free fixedT d fi (update fixedT d ri terminal state)) := by
            rw [update_joinInputs_inr]
        _ = _ := ih _

/-- **Cut-tree unfolding of the ordered integral**: the free block at the
inherited tuple, then the fixed block at the copied boundary of the current
complete free input. -/
theorem orderedIntegral_cut
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (inputs : Inputs (CutTree.cut selection free fixedT) d) :
    orderedIntegral (CutTree.cut selection free fixedT) d id epsilon source fixed
        (terminalExecutionOrder (CutTree.cut selection free fixedT)) G inputs =
      (terminalExecutionOrder free).foldr
        (normalizedStep free d id epsilon (fun terminal => source (.inl terminal))
          (generalCutFreeFixedParameters data wf selection d fixed))
        (fun current => (terminalExecutionOrder fixedT).foldr
          (normalizedStep fixedT d id epsilon (fun terminal => source (.inr terminal))
            (generalCutOutputFixedParameters data wf selection d false
              (generalCutAnchoredParameters data wf selection d fixed
                ((terminalMeasurableEquiv free d).symm current))))
          (fun other => G (originalState (CutTree.cut selection free fixedT) d fixed
            (joinInputs selection free fixedT d current other)))
          (fun part => inputs (.inr part)))
        (fun part => inputs (.inl part)) := by
  unfold orderedIntegral
  rw [terminalExecutionOrder_cut]
  refine (congrFun List.foldr_append inputs).trans ?_
  conv_lhs => rw [← joinInputs_split selection free fixedT d inputs]
  refine (foldr_map_inl selection free fixedT d epsilon source fixed _ _ _ _).trans ?_
  refine congrArg (fun H => List.foldr
    (normalizedStep free d id epsilon (fun terminal => source (.inl terminal))
      (generalCutFreeFixedParameters data wf selection d fixed)) H
    (terminalExecutionOrder free) (fun part => inputs (.inl part))) ?_
  funext current
  exact foldr_map_inr selection free fixedT d epsilon source fixed _ _ current _

end Blocks

section States

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixedT : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false)) (d : ℕ)
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)

/-- The final state of a cut is the recovery of the two children's final states,
the fixed child read at the copied boundary of the SAME free input. -/
theorem originalState_cut_join (fi : Inputs free d) (ri : Inputs fixedT d) :
    originalState (CutTree.cut selection free fixedT) d fixed
        (joinInputs selection free fixedT d fi ri) =
      recoverOriginalCutPair data wf selection d
        (originalState free d (generalCutFreeFixedParameters data wf selection d fixed) fi,
          originalState fixedT d (generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d fixed
              ((terminalMeasurableEquiv free d).symm fi))) ri) :=
  (ActualRetainedCutCoordinateBridge.recoverOriginalCutPair_associated data wf selection d fixed
    ((terminalMeasurableEquiv free d).symm fi) ((terminalMeasurableEquiv fixedT d).symm ri)).symm

/-- The copied boundary of the free child's final state is the fixed child's
inherited tuple in the ordered integral. -/
theorem copiedBoundaryAt_originalState (fi : Inputs free d) :
    copiedBoundaryAt data wf selection d fixed
        (originalState free d (generalCutFreeFixedParameters data wf selection d fixed) fi) =
      generalCutOutputFixedParameters data wf selection d false
        (generalCutAnchoredParameters data wf selection d fixed
          ((terminalMeasurableEquiv free d).symm fi)) := by
  have read : (definition73RestrictStarPhase d (generalCutOutputData data wf selection true).incidence
        (originalState free d (generalCutFreeFixedParameters data wf selection d fixed) fi).1,
      (originalState free d (generalCutFreeFixedParameters data wf selection d fixed) fi).2) =
      (terminalMeasurableEquiv free d).symm fi := by
    have inverse := (nonfullFixedCoordinateMeasurableEquiv (d := d)
      (M := (generalCutOutputData data wf selection true).incidence)).apply_symm_apply
      ((terminalMeasurableEquiv free d).symm fi,
        generalCutFreeFixedParameters data wf selection d fixed)
    rw [nonfullFixedCoordinateMeasurableEquiv_apply] at inverse
    exact congrArg Prod.fst inverse
  unfold copiedBoundaryAt
  rw [read]

end States

section Peel

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixedT : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

/-- **One genuine cut step, flattened.** If the free child's kernel is flat (at
every tuple, test and input) and the fixed child's ordered integral is its
kernel (at every tuple, test and input), then the composed step kernel of the
cut is flat. -/
theorem topStep_flat {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (nextKernel : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence)) [IsSFiniteKernel nextKernel]
    (leafKernel : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence)) [IsSFiniteKernel leafKernel]
    (source : (terminal : TerminalComponent (CutTree.cut selection free fixedT)) →
      Kernel (Definition73FixedPhaseConfiguration d
          (terminalData (CutTree.cut selection free fixedT) terminal).incidence)
        (Definition73AllEdgeRealAssociatedVariables d
          (terminalData (CutTree.cut selection free fixedT) terminal).incidence))
    (next : ∀ (fixed : Definition73FixedPhaseConfiguration d
        (generalCutOutputData data wf selection true).incidence)
      (G : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence → ℝ≥0∞), Measurable G →
      ∀ inputs : Inputs free d,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf selection true).incidence epsilon) *
            ∫⁻ state, G state ∂nextKernel fixed =
          orderedIntegral free d id epsilon (fun terminal => source (.inl terminal)) fixed
            (terminalExecutionOrder free) G inputs)
    (leaf : ∀ (fixed : Definition73FixedPhaseConfiguration d
        (generalCutOutputData data wf selection false).incidence)
      (Q : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence → ℝ≥0∞), Measurable Q →
      ∀ inputs : Inputs fixedT d,
        orderedIntegral fixedT d id epsilon (fun terminal => source (.inr terminal)) fixed
            (terminalExecutionOrder fixedT) Q inputs =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ state, Q state ∂leafKernel fixed)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) (hG : Measurable G)
    (inputs : Inputs (CutTree.cut selection free fixedT) d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, G state ∂topStepKernel data wf selection d nextKernel leafKernel fixed =
      orderedIntegral (CutTree.cut selection free fixedT) d id epsilon source fixed
        (terminalExecutionOrder (CutTree.cut selection free fixedT)) G inputs := by
  let freeFactor := definition73AssociatedEpsilonFactor d
    (generalCutOutputData data wf selection true).incidence epsilon
  let leafFactor := definition73AssociatedEpsilonFactor d
    (generalCutOutputData data wf selection false).incidence epsilon
  have freeNonneg : 0 ≤ freeFactor := (zpow_pos he _).le
  have split : definition73AssociatedEpsilonFactor d data.incidence epsilon =
      freeFactor * leafFactor :=
    (generalCutOutput_associatedEpsilonFactor_mul data wf selection d he.ne').symm
  have boundaryMeasurable : Measurable (copiedBoundaryAt data wf selection d fixed) :=
    (measurable_copiedBoundaryAt_pair data wf selection d).comp
      (measurable_const.prodMk measurable_id)
  let shifted := leafKernel.comap (copiedBoundaryAt data wf selection d fixed) boundaryMeasurable
  haveI : IsSFiniteKernel shifted := by
    dsimp only [shifted]
    infer_instance
  let inner : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence → ℝ≥0∞ := fun state =>
    ENNReal.ofReal leafFactor * ∫⁻ leafState,
      G (recoverOriginalCutPair data wf selection d (state, leafState))
      ∂leafKernel (copiedBoundaryAt data wf selection d fixed state)
  have innerMeasurable : Measurable inner :=
    ((hG.comp (measurable_recoverOriginalCutPair data wf selection d)).lintegral_kernel_prod_right'
      (κ := shifted)).const_mul _
  have inherited : inheritedFixed data wf selection d fixed =
      generalCutFreeFixedParameters data wf selection d fixed :=
    generalCutOutputFixedParameters_anchored_free data wf selection d fixed _
  calc ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, G state ∂topStepKernel data wf selection d nextKernel leafKernel fixed
      = ENNReal.ofReal freeFactor * ∫⁻ state, inner state
          ∂nextKernel (generalCutFreeFixedParameters data wf selection d fixed) := by
        rw [lintegral_topStepKernel data wf selection d nextKernel leafKernel fixed hG, split,
          ENNReal.ofReal_mul freeNonneg, mul_assoc, inherited,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = orderedIntegral free d id epsilon (fun terminal => source (.inl terminal))
          (generalCutFreeFixedParameters data wf selection d fixed)
          (terminalExecutionOrder free) inner (fun part => inputs (.inl part)) :=
        next _ inner innerMeasurable _
    _ = _ := by
        refine Eq.trans ?_ (orderedIntegral_cut selection free fixedT d epsilon source fixed G
          inputs).symm
        unfold orderedIntegral
        refine congrArg (fun H => List.foldr
          (normalizedStep free d id epsilon (fun terminal => source (.inl terminal))
            (generalCutFreeFixedParameters data wf selection d fixed)) H
          (terminalExecutionOrder free) (fun part => inputs (.inl part))) ?_
        funext current
        let freeState := originalState free d
          (generalCutFreeFixedParameters data wf selection d fixed) current
        have tests : (fun other => G (originalState (CutTree.cut selection free fixedT) d fixed
              (joinInputs selection free fixedT d current other))) =
            fun other => (fun leafState =>
              G (recoverOriginalCutPair data wf selection d (freeState, leafState)))
              (originalState fixedT d (generalCutOutputFixedParameters data wf selection d false
                (generalCutAnchoredParameters data wf selection d fixed
                  ((terminalMeasurableEquiv free d).symm current))) other) := by
          funext other
          rw [originalState_cut_join]
        have leafMeasurable : Measurable (fun leafState =>
            G (recoverOriginalCutPair data wf selection d (freeState, leafState))) :=
          (hG.comp (measurable_recoverOriginalCutPair data wf selection d)).comp
            measurable_prodMk_left
        have readLeaf := leaf (generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d fixed
              ((terminalMeasurableEquiv free d).symm current)))
          _ leafMeasurable (fun part => inputs (.inr part))
        unfold orderedIntegral at readLeaf
        change inner freeState = _
        rw [tests, readLeaf]
        change ENNReal.ofReal leafFactor * _ = ENNReal.ofReal leafFactor * _
        rw [copiedBoundaryAt_originalState]

end Peel

end

end Boltzmann.Molecule.Section14FixedTopSpineFlatProof
