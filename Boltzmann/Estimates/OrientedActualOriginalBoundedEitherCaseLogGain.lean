module

public import Boltzmann.Estimates.OrientedActualOriginalEitherCaseLogGain

/-!
# Finite bounded incoming tests under either original paper hypothesis

Locked arXiv:2408.07818v3,
Proposition 9.3(1), printed pages 78--79, and the fixed-threshold
convention on page 14.

The incoming bond is F.bottom1=G.top0 and the original fixed ends are
F.bottom0 and G.top1. The original ALL-fixed tuple, actual dependent F/G
kernels, recovered original test and original epsilon prefactor are kept.
The existing unit-test theorem supplies both literal alternatives at one
threshold: different ORIGINAL layers OR original support condition (9.22).

For positive finite B, Q/B has unit bound and its nonzero support is
contained in the SAME original support. Both actual integrations scale
by B, and genuine outer L1 follows from the unit theorem. When B=0, the
original Q and its actual profile vanish pointwise, without division.
The common Ktotal threshold is fixed before upsilon, the original fixed
tuple, Q, B and the arbitrary real velocity-support exponent.

No new geometry, source identity, contact estimate, L1 or input essential
norm premise is used. This is a bounded actual nested-source consumer;
the separate original RN representative bridge and other physical-source
identifications are not asserted by this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualOriginalBoundedEitherCaseLogGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery OrientedActualOriginalEitherCaseLogGain
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- Finite pointwise-B tests under either original paper hypothesis have
genuine actual outer L1 and the SAME original-normalized logarithmic gain.
The common smallness threshold does not depend on B, the tuple or Q. -/
theorem integrable_and_abs_normalizedIntegral_le_original_bounded_either_case_log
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
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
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
        B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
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
  let z₁ := originalFixed firstFixed
  let fixedSource := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    ∫ fixedState,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂fixedSource freeState
  let source := retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let logPower := |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
  change Integrable H source ∧
    |factor * ∫ freeState, H freeState ∂source| ≤ B * epsilon ^ upsilon * logPower
  by_cases zeroBound : B = 0
  · have zeroTest : Q = fun _ => 0 := by
      funext state
      have absolute : |Q state| ≤ 0 := by simpa only [zeroBound] using bound state
      exact abs_eq_zero.mp (le_antisymm absolute (abs_nonneg _))
    have zeroProfile : H = fun _ => 0 := by
      funext freeState
      simp only [H, zeroTest, integral_zero]
    refine ⟨?_, ?_⟩
    · rw [zeroProfile]
      exact integrable_zero _ ℝ source
    · simp only [zeroProfile, integral_zero, mul_zero, abs_zero, zeroBound, zero_mul, le_refl]
  · have positiveBound : 0 < B := lt_of_le_of_ne hB (Ne.symm zeroBound)
    let unitTest := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      Q state / B
    have measurableUnit : Measurable unitTest := hQ.div_const B
    have unitBound : ∀ state, |unitTest state| ≤ 1 := by
      intro state
      change |Q state / B| ≤ 1
      rw [abs_div, abs_of_pos positiveBound]
      exact (div_le_one positiveBound).mpr (bound state)
    have originalNonzero (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (nonzero : unitTest state ≠ 0) : Q state ≠ 0 := by
      intro zero
      exact nonzero (by simp only [unitTest, zero, zero_div])
    let unitProfile := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      ∫ fixedState,
        unitTest (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂fixedSource freeState
    have gain := integrable_and_abs_normalizedIntegral_le_original_either_case_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd2 he tau hsmall upsilon hupsilon
      originalFixed Cstar unitTest measurableUnit unitBound
      (fun state nonzero => support state (originalNonzero state nonzero))
      (by
        rcases paperCases with differentLayers | separated
        · exact Or.inl differentLayers
        · exact Or.inr (fun state nonzero => separated state (originalNonzero state nonzero)))
    change Integrable unitProfile source ∧
      |factor * ∫ freeState, unitProfile freeState ∂source| ≤
        epsilon ^ upsilon * logPower at gain
    have innerScaling (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
        unitProfile freeState = H freeState / B :=
      integral_div B (fun fixedState =>
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState)))
    have profileScaling : H = fun freeState => unitProfile freeState * B := by
      funext freeState
      rw [innerScaling]
      exact (div_mul_cancel₀ (H freeState) zeroBound).symm
    have outerScaling : (∫ freeState, H freeState ∂source) =
        (∫ freeState, unitProfile freeState ∂source) * B := by
      rw [profileScaling]
      exact integral_mul_const B unitProfile
    refine ⟨?_, ?_⟩
    · rw [profileScaling]
      exact gain.1.mul_const B
    · calc
        |factor * ∫ freeState, H freeState ∂source| =
            B * |factor * ∫ freeState, unitProfile freeState ∂source| := by
          rw [outerScaling]
          have product : factor * ((∫ freeState, unitProfile freeState ∂source) * B) =
              B * (factor * ∫ freeState, unitProfile freeState ∂source) := by ring
          rw [product, abs_mul, abs_of_nonneg hB]
        _ ≤ B * (epsilon ^ upsilon * logPower) :=
          mul_le_mul_of_nonneg_left gain.2 hB
        _ = B * epsilon ^ upsilon * logPower := (mul_assoc _ _ _).symm

end

end Boltzmann.Molecule.OrientedActualOriginalBoundedEitherCaseLogGain
