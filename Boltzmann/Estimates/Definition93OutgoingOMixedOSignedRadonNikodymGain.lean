module

public import Boltzmann.Molecule.Definition93OutgoingOMixedBoundaryDensity
public import Boltzmann.Estimates.Definition93OutgoingOMixedOBoundedEitherGain
public import Boltzmann.Molecule.IteratedSignedLowerDecomposition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Signed original mixed-boundary O density and its uniform gain

Locked arXiv:2408.07818v3, Definition 7.3(4)
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The signed boundary function is defined from the TWO weighted marginals
of the independent ORIGINAL scheduled joint source, with weights ofReal Q
and ofReal (-Q). Their RN derivatives use native volume on ALL original
fixed phases. Original F.bottom0/G.top1 flags are unchanged, both atoms
are O, and the legal outgoing bond is literal F.top1=G.bottom0.

The exact nonnegative mixed-boundary law identifies both RN derivatives
with actual-free/raw-G lower profiles AE. Raw G is zero or unit Dirac,
so each measurable real fiber is integrable. The bounded-either source
gain applied to max Q 0 and max (-Q) 0 gives genuine independent-slice
L1. The signed-source equivalence and actual-source cutoff equality
then give both outer real profile L1 facts, before lower-to-real
subtraction. No outer L1 or density identity is assumed.

The resulting AE representative is the normalized ORIGINAL native
phase-pair slice integral, evaluated at the literal fixedPairChart.
Its output eLpNorm uses native ALL-fixed volume and the same common
threshold, finite B, real exponent and original epsilon factor. The
positive part is taken before G integration; it is not the positive
part of a signed profile. No global fixed-volume integrability,
ambient-AE input restriction, every physical fiber or unrestricted
Delta/full Proposition 9.3 identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedOSignedRadonNikodymGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OrientedOriginalFixedPairVolume
open OutgoingOMixedBottomChart OutgoingOMixedOriginalMiddleLift OutgoingOMixedCutoffProfile
open OutgoingOMixedBoundaryDensity OutgoingOMixedOBoundedEitherGain
open OrientedTwoAtomCutCarriers IteratedSignedLowerDecomposition
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original signed RN boundary function is measurable, agrees with
the normalized ORIGINAL native slice AE, and satisfies the finite-B
logarithmic output bound under either literal original paper case. -/
theorem measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hOG : data.incidence.atomKind G = .O)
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
    let originalSource := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun originalFixed => factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
    let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
    let bottomChart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d
    let originalSlice := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
      schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
        (volume : Measure (PhasePoint d)).map (fun second : PhasePoint d =>
          bottomChart.symm ((fixedChart originalFixed).1, (second, (fixedChart originalFixed).2)))
    let J := fun originalFixed => factor * ∫ state, Q state ∂originalSlice originalFixed
    Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
      eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) := by
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let originalSource := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let boundaryVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
  let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let RQ := fun originalFixed : Boundary => factor *
    ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
      (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
  let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
  let bottomChart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  let originalSlice := fun originalFixed : Boundary =>
    schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
      (volume : Measure (PhasePoint d)).map (fun second : PhasePoint d =>
        bottomChart.symm ((fixedChart originalFixed).1, (second, (fixedChart originalFixed).2)))
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let freePresentation := freePresentations freeAtom
  let freeSource := fun originalFixed : Boundary =>
    retainedFixedBottomKernel freeSchedule freePresentations epsilon
      (fun _ : FixedBottomEdge Free => (fixedChart originalFixed).1)
  let lift := fun (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation (fixedChart originalFixed) freeState
  let fixedSource := fun (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    (presentations G).definition73RawAtomStateKernel epsilon (lift originalFixed freeState)
  let profile := fun (test : Original → ℝ) (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    ∫ original, test original ∂fixedSource originalFixed freeState
  let density := fun (test : Original → ℝ≥0∞) (originalFixed : Boundary) =>
    ∫⁻ freeState, ∫⁻ original, test original
      ∂fixedSource originalFixed freeState ∂freeSource originalFixed
  let J := fun originalFixed : Boundary =>
    factor * ∫ original, Q original ∂originalSlice originalFixed
  let gainConstant := B * epsilon ^ upsilon *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
  change Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
    eLpNorm RQ ∞ boundaryVolume ≤ ENNReal.ofReal gainConstant
  have gainFor (test : Original → ℝ) (hTest : Measurable test)
      (testBound : ∀ state, |test state| ≤ B)
      (supportInclusion : ∀ state, test state ≠ 0 → Q state ≠ 0)
      (originalFixed : Boundary) :
      Integrable test (originalSlice originalFixed) ∧
        |factor * ∫ original, test original ∂originalSlice originalFixed| ≤ gainConstant := by
    exact integrable_and_abs_normalizedIntegral_le_original_bounded_either_O_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO hOG hd2 he tau hsmall upsilon hupsilon
      (fixedChart originalFixed) Cstar test hTest B hB testBound
      (fun state nonzero => support state (supportInclusion state nonzero))
      (by
        rcases paperCases with differentLayers | separated
        · exact Or.inl differentLayers
        · exact Or.inr (fun state nonzero => separated state (supportInclusion state nonzero)))
  have transportFor (test : Original → ℝ) (hTest : Measurable test)
      (originalFixed : Boundary) :
      (Integrable test (originalSlice originalFixed) ↔
        Integrable (profile test originalFixed) (freeSource originalFixed)) ∧
      (∫ original, test original ∂originalSlice originalFixed) =
        ∫ freeState, profile test originalFixed freeState ∂freeSource originalFixed := by
    let cutoff := signedProfile data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation (fixedChart originalFixed) epsilon test
    have transported := OutgoingOMixedSignedSource.integrable_iff_and_integral_eq_actualFree_profile
      data wellFormed F G different exhaustive presentations 1 bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon (fixedChart originalFixed) test hTest
    have cutoffAE := (signedProfile_ae_eq_actualFree
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond
      fixed_shape noEmpty schedule epsilon (fixedChart originalFixed) test hTest).1
    change cutoff =ᵐ[freeSource originalFixed] profile test originalFixed at cutoffAE
    have equivalence : Integrable test (originalSlice originalFixed) ↔
        Integrable cutoff (freeSource originalFixed) := transported.1
    have signedIdentity : (∫ original, test original ∂originalSlice originalFixed) =
        ∫ freeState, cutoff freeState ∂freeSource originalFixed := transported.2.1
    exact ⟨equivalence.trans (integrable_congr cutoffAE),
      signedIdentity.trans (integral_congr_ae cutoffAE)⟩
  let positiveTest := fun state : Original => max (Q state) 0
  let negativeTest := fun state : Original => max (-Q state) 0
  have positiveBound (state : Original) : |positiveTest state| ≤ B := by
    change |max (Q state) 0| ≤ B
    rw [abs_of_nonneg (le_max_right (Q state) 0)]
    exact max_le ((le_abs_self _).trans (bound state)) hB
  have negativeBound (state : Original) : |negativeTest state| ≤ B := by
    change |max (-Q state) 0| ≤ B
    rw [abs_of_nonneg (le_max_right (-Q state) 0)]
    exact max_le ((neg_le_abs _).trans (bound state)) hB
  have positiveSupport (state : Original) (nonzero : positiveTest state ≠ 0) : Q state ≠ 0 := by
    intro zero
    apply nonzero
    simp only [positiveTest, zero, max_self]
  have negativeSupport (state : Original) (nonzero : negativeTest state ≠ 0) : Q state ≠ 0 := by
    intro zero
    apply nonzero
    simp only [negativeTest, zero, neg_zero, max_self]
  have innerIntegrable (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      Integrable Q (fixedSource originalFixed freeState) :=
    (OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      (presentations G) epsilon (lift originalFixed freeState) Q hQ).1
  have signedDecomposition (originalFixed : Boundary) :
      (∫ original, Q original ∂originalSlice originalFixed) =
        (density (fun state => ENNReal.ofReal (Q state)) originalFixed).toReal -
        (density (fun state => ENNReal.ofReal (-Q state)) originalFixed).toReal := by
    have positiveSlice := (gainFor positiveTest (hQ.max measurable_const)
      positiveBound positiveSupport originalFixed).1
    have negativeSlice := (gainFor negativeTest (hQ.neg.max measurable_const)
      negativeBound negativeSupport originalFixed).1
    have positiveIntegrable :=
      (transportFor positiveTest (hQ.max measurable_const) originalFixed).1.mp positiveSlice
    have negativeIntegrable :=
      (transportFor negativeTest (hQ.neg.max measurable_const) originalFixed).1.mp negativeSlice
    calc
      _ = ∫ freeState, profile Q originalFixed freeState ∂freeSource originalFixed :=
        (transportFor Q hQ originalFixed).2
      _ = _ := (integrable_and_integral_integral_eq_toReal_pos_sub_neg
        (freeSource originalFixed) (fixedSource originalFixed)
        (fun _ original => Q original) (innerIntegrable originalFixed)
        positiveIntegrable negativeIntegrable).2
  have positiveIdentification :=
    (measurable_map_withDensity_and_rnDeriv_eq_actualFree_density
      data wellFormed F G different exhaustive presentations 1 bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hOG epsilon
      (ENNReal.measurable_ofReal.comp hQ)).2.2
  have negativeIdentification :=
    (measurable_map_withDensity_and_rnDeriv_eq_actualFree_density
      data wellFormed F G different exhaustive presentations 1 bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hOG epsilon
      (ENNReal.measurable_ofReal.comp hQ.neg)).2.2
  change positiveMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume]
    density (fun state => ENNReal.ofReal (Q state)) at positiveIdentification
  change negativeMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume]
    density (fun state => ENNReal.ofReal (-Q state)) at negativeIdentification
  have measurableRQ : Measurable RQ :=
    measurable_const.mul
      ((ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv positiveMarginal boundaryVolume)).sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv negativeMarginal boundaryVolume)))
  have actualEquality : RQ =ᵐ[boundaryVolume] J := by
    filter_upwards [positiveIdentification, negativeIdentification] with originalFixed hpos hneg
    change factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal) =
      factor * ∫ original, Q original ∂originalSlice originalFixed
    rw [hpos, hneg, signedDecomposition originalFixed]
  refine ⟨measurableRQ, actualEquality, ?_⟩
  rw [eLpNorm_exponent_top measurableRQ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [actualEquality] with originalFixed equality
  rw [equality]
  have estimate := (gainFor Q hQ bound (fun _ nonzero => nonzero) originalFixed).2
  simpa only [J, Real.norm_eq_abs] using estimate

end

end Boltzmann.Molecule.OutgoingOMixedOSignedRadonNikodymGain
