module

public import Boltzmann.Estimates.OrientedActualDistinctLayerOriginalLogGain
public import Boltzmann.Estimates.OrientedActualOriginalLogGain

/-!
# Both original hypotheses in the oriented Proposition9.3(1) gain

Locked arXiv:2408.07818v3, Proposition9.3(1),
printed78--79. The already derived different-layer and literal(9.22)
branches now share one explicit threshold before the tuple, real support
exponent and original test. The disjunction is the paper's alternative:
different original layer labels OR the pointwise original support condition.
Neither branch is replaced by an uninhabited source or estimate package.

The common threshold is the larger distinct-layer coefficient. Its extra
short-window coefficient is nonnegative, so the alternative branch's
threshold follows monotonically. Both previously proved genuine L1 and
original-normalized estimates are retained verbatim. This still covers
only the explicit oriented j=2 regular source, not all orientations,
physical indicators or complete Proposition9.3/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualOriginalEitherCaseLogGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- The two literal paper alternatives imply the same oriented original
gain with a common threshold and unchanged integrability conclusion. -/
theorem integrable_and_abs_normalizedIntegral_le_original_either_case_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktotal : ℝ := Kbox +
        (HardSphere.collisionSphereMeasure d Set.univ).toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 Ktotal)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ originalState, Q originalState ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    let Free := (generalCutOutputData data wellFormed {F} true).incidence
    let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    let z₁ := originalFixed firstFixed
    let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d Free freeState.1))
      let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
          fixedPresentations epsilon fixedTop
    Integrable H (retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ freeState, H freeState
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)| ≤
        epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  rcases paperCases with differentLayers | separated
  · exact OrientedActualDistinctLayerOriginalLogGain.integrable_and_abs_normalizedIntegral_le_original_distinct_layers_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd2 he tau differentLayers
      hsmall upsilon hupsilon originalFixed Cstar Q hQ bound support
  · refine OrientedActualOriginalLogGain.integrable_and_abs_normalizedIntegral_le_original_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd2 he tau ?_
      upsilon hupsilon originalFixed Cstar Q hQ bound
      (fun originalState nonzero => ⟨(support originalState nonzero).1,
        (support originalState nonzero).2, separated originalState nonzero⟩)
    dsimp only at hsmall ⊢
    apply hsmall.trans
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply max_le_max le_rfl
    exact le_add_of_nonneg_right (by positivity)

end

end Boltzmann.Molecule.OrientedActualOriginalEitherCaseLogGain
