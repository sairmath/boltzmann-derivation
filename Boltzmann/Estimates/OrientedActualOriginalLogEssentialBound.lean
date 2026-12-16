module

public import Boltzmann.Estimates.OrientedActualOriginalLogGain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Native ALL-fixed essential bound for the actual signed nested source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the oriented j=2 source and literal alternative (9.22).

The original normalized actual nested signed integral is a measurable
function of the COMPLETE original fixed-end tuple. Joint measurability of
the actual dependent G profile is integrated through the actual s-finite
F retained-bottom kernel, pulled back by the literal first fixed reader.
The original associated epsilon prefactor is multiplied only afterwards.

The already proved uniform pointwise logarithmic estimate then gives its
native ALL-fixed volume eLpNorm at infinity. No endpoint-speed, source-law,
fiber-integrability or extra measurability premise is introduced. The
smallness threshold remains fixed before the tuple, real exponent and Q.

The essential bound is for this CONSTRUCTED actual nested function, on
the original fixed carrier. It does not identify an every-input original
mixed-fixed fiber, a physical Delta or I_M operator, or an ambient-AE test
restriction. The supplied test bound and original support are pointwise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualOriginalLogEssentialBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery GeneralCutActualFixedSignedIntegralMeasurable
open OrientedActualOriginalLogGain
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual original-normalized nested functional is measurable in
the original ALL-fixed parameters, with the uniform native essential bound.
The physical dimension, original prefactor and dependent inner tuple are
unchanged; this is not a claim about an unidentified physical fiber. -/
theorem measurable_and_eLpNorm_top_normalizedIntegral_le_original_log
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
      epsilon ≤ Real.exp (-(max 1 Kbox)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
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
    let H := fun input : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d Free =>
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d input.1
          (definition73RestrictStarPhase d Free input.2.1))
      let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (input.2, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
          fixedPresentations epsilon fixedTop
    let J := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ freeState, H (originalFixed, freeState)
          ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
            (fun _ => originalFixed firstFixed)
    Measurable J ∧
      eLpNorm J ∞ (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) ≤
        ENNReal.ofReal (epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) := by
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
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let H := fun input : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d Free =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d input.1
        (definition73RestrictStarPhase d Free input.2.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    ∫ fixedState,
      Q (recoverOriginalCutPair data wellFormed {F} d (input.2, fixedState))
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  let J := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ freeState, H (originalFixed, freeState)
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
          (fun _ => originalFixed firstFixed)
  have hH : Measurable H := measurable_integral_actual_fixed_output_original_test
    data wellFormed {F} presentations fixedSchedule epsilon hQ
  let freeKernel := retainedFixedBottomKernel (d := d) freeSchedule freePresentations epsilon
  letI : IsSFiniteKernel freeKernel :=
    isSFiniteKernel_retainedFixedBottomKernel freeSchedule freePresentations epsilon
  let bottom := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (_ : FixedBottomEdge Free) => originalFixed firstFixed
  have hBottom : Measurable bottom := by
    apply Measurable.of_eval
    intro _edge
    exact measurable_pi_apply firstFixed
  let conditionalFree := freeKernel.comap bottom hBottom
  letI : IsSFiniteKernel conditionalFree := by
    dsimp only [conditionalFree]
    infer_instance
  have integrated : Measurable
      (fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
        ∫ freeState, H (originalFixed, freeState) ∂conditionalFree originalFixed) :=
    (hH.stronglyMeasurable.integral_kernel_prod_right' (κ := conditionalFree)).measurable
  have hJ : Measurable J := measurable_const.mul integrated
  change Measurable J ∧
    eLpNorm J ∞ (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2))
  refine ⟨hJ, ?_⟩
  rw [eLpNorm_exponent_top hJ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  exact Filter.Eventually.of_forall fun originalFixed => by
    have gain := integrable_and_abs_normalizedIntegral_le_original_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd2 he tau hsmall upsilon hupsilon
      originalFixed Cstar Q hQ bound support
    have estimate := gain.2
    change |J originalFixed| ≤ epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) at estimate
    simpa only [Real.norm_eq_abs] using estimate

end

end Boltzmann.Molecule.OrientedActualOriginalLogEssentialBound
