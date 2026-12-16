module

public import Boltzmann.Molecule.Definition93OutgoingOMixedBoundaryDensity
public import Boltzmann.Estimates.Definition93OutgoingOMixedCBoundedEitherGain
public import Boltzmann.Molecule.IteratedSignedLowerDecomposition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Signed original mixed-boundary RN gain for either outgoing C slot

Locked arXiv:2408.07818v3, Definition 7.3(4),
Proposition 8.14 and Proposition 9.3(1), printed pages 64--65, 71--74 and
78--79. The original fixed flags are F.bottom0/G.top1, with F=C and G=O.

The signed boundary function is defined independently from the TWO original
scheduled-joint weighted marginals of ofReal Q and ofReal (-Q). Their RN
derivatives use native ALL-fixed volume, and the original epsilon factor
multiplies their real difference. The resulting function agrees AE with
the normalized integral over the independently constructed original native
phase-pair slice at the literal fixedPairChart boundary.

Every raw G fiber is genuinely integrable by its zero-or-unit-Dirac law.
Both outer max-positive and max-negative profiles are integrable by the
bounded original-slice gain, exact signed-source transport and the cutoff
AE identity on the ACTUAL free kernel. Only then is the signed lower
decomposition used. No global native-boundary L1 or finiteness of either
whole weighted marginal is assumed.

Either original layer inequality or literal original (9.22) is retained.
The threshold is the exact C bounded-either threshold and precedes upsilon,
Cstar, Q and B. The C double logarithm yields exponent p+3, with arbitrary
real Cstar and p=(d+1)*max 0 Cstar. This is an output essential-supremum
bound on native ALL-fixed volume, not an every-physical-fiber identity,
ambient-AE restriction, unrestricted Delta or complete Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedCSignedRadonNikodymGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OrientedOriginalFixedPairVolume
open OutgoingOMixedBottomChart OutgoingOMixedOriginalMiddleLift
open OutgoingOMixedCutoffProfile OutgoingOMixedSignedSource
open OutgoingOMixedBoundaryDensity OutgoingOMixedCBoundedEitherGain
open IteratedSignedLowerDecomposition OrientedTwoAtomCutCarriers
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original signed RN boundary function is measurable, agrees AE
with the original native slice, and has the exact bounded-either C log gain. -/
theorem measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_C_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
      let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
      let K_C : ℝ :=
        (2 : ℝ) ^ (d + 1) *
          (D₀ * (tau.1 : ℝ) + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * (tau.1 : ℝ) * q) +
        D₀ * (tau.1 : ℝ) * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
        (3 + T) * (tau.1 : ℝ) * sigma.toReal * (2 : ℝ) ^ d +
        4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      let Ktotal : ℝ := K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)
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
    let positiveMarginal :=
      (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal :=
      (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun originalFixed => factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
    let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
    let bottomChart := originalBottomTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let originalSlice := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
      schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
        (volume : Measure (PhasePoint d)).map (fun second =>
          bottomChart.symm ((fixedChart originalFixed).1, (second, (fixedChart originalFixed).2)))
    let J := fun originalFixed => factor * ∫ state, Q state ∂originalSlice originalFixed
    Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
      eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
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
  let bottomChart := originalBottomTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let originalSlice := fun originalFixed : Boundary =>
    schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
      (volume : Measure (PhasePoint d)).map (fun second =>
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
  let fiber := fun (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    (presentations G).definition73RawAtomStateKernel epsilon (lift originalFixed freeState)
  let profile := fun (test : Original → ℝ) (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    ∫ original, test original ∂fiber originalFixed freeState
  let density := fun (test : Original → ℝ≥0∞) (originalFixed : Boundary) =>
    ∫⁻ freeState, ∫⁻ original, test original
      ∂fiber originalFixed freeState ∂freeSource originalFixed
  let J := fun originalFixed : Boundary =>
    factor * ∫ original, Q original ∂originalSlice originalFixed
  let gainConstant := B * epsilon ^ upsilon *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
  change Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
    eLpNorm RQ ∞ boundaryVolume ≤ ENNReal.ofReal gainConstant
  have gainFor (test : Original → ℝ) (hTest : Measurable test)
      (testBound : ∀ state, |test state| ≤ B)
      (supportInclusion : ∀ state, test state ≠ 0 → Q state ≠ 0)
      (originalFixed : Boundary) :
      Integrable test (originalSlice originalFixed) ∧
        |factor * ∫ state, test state ∂originalSlice originalFixed| ≤ gainConstant := by
    exact integrable_and_abs_normalizedIntegral_le_bounded_either_case_C_log
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hC hO hd2 he tau hsmall upsilon hupsilon
      (fixedChart originalFixed) Cstar test hTest B hB testBound
      (fun state nonzero => support state (supportInclusion state nonzero))
      (by
        rcases paperCases with differentLayers | separated
        · exact Or.inl differentLayers
        · exact Or.inr (fun state nonzero =>
            separated state (supportInclusion state nonzero)))
  have profileTransfer (test : Original → ℝ) (hTest : Measurable test)
      (originalFixed : Boundary) :
      (Integrable test (originalSlice originalFixed) →
        Integrable (profile test originalFixed) (freeSource originalFixed)) ∧
      (∫ state, test state ∂originalSlice originalFixed) =
        ∫ freeState, profile test originalFixed freeState ∂freeSource originalFixed := by
    let cutoff := signedProfile data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation
      (fixedChart originalFixed) epsilon test
    have transported := integrable_iff_and_integral_eq_actualFree_profile
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon (fixedChart originalFixed) test hTest
    have cutoffAE := signedProfile_ae_eq_actualFree
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond
      fixed_shape noEmpty schedule epsilon (fixedChart originalFixed) test hTest
    have equality : cutoff =ᵐ[freeSource originalFixed] profile test originalFixed := cutoffAE.1
    have criterion : Integrable test (originalSlice originalFixed) ↔
        Integrable cutoff (freeSource originalFixed) := transported.1
    have signedEquality : (∫ state, test state ∂originalSlice originalFixed) =
        ∫ freeState, cutoff freeState ∂freeSource originalFixed := transported.2.1
    exact ⟨fun integrable => (criterion.mp integrable).congr equality,
      signedEquality.trans (integral_congr_ae equality)⟩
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
      Integrable Q (fiber originalFixed freeState) :=
    (OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      (presentations G) epsilon (lift originalFixed freeState) Q hQ).1
  have signedDecomposition (originalFixed : Boundary) :
      (∫ freeState, profile Q originalFixed freeState ∂freeSource originalFixed) =
        (density (fun state => ENNReal.ofReal (Q state)) originalFixed).toReal -
        (density (fun state => ENNReal.ofReal (-Q state)) originalFixed).toReal := by
    have positiveIntegrable :=
      (profileTransfer positiveTest (hQ.max measurable_const) originalFixed).1
        (gainFor positiveTest (hQ.max measurable_const)
          positiveBound positiveSupport originalFixed).1
    have negativeIntegrable :=
      (profileTransfer negativeTest (hQ.neg.max measurable_const) originalFixed).1
        (gainFor negativeTest (hQ.neg.max measurable_const)
          negativeBound negativeSupport originalFixed).1
    exact (integrable_and_integral_integral_eq_toReal_pos_sub_neg
      (freeSource originalFixed) (fiber originalFixed) (fun _ original => Q original)
      (innerIntegrable originalFixed) positiveIntegrable negativeIntegrable).2
  have positiveIdentification :=
    (measurable_map_withDensity_and_rnDeriv_eq_actualFree_density
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO epsilon
      (ENNReal.measurable_ofReal.comp hQ)).2.2
  have negativeIdentification :=
    (measurable_map_withDensity_and_rnDeriv_eq_actualFree_density
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO epsilon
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
    rw [hpos, hneg, (profileTransfer Q hQ originalFixed).2, signedDecomposition originalFixed]
  refine ⟨measurableRQ, actualEquality, ?_⟩
  rw [eLpNorm_exponent_top measurableRQ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [actualEquality] with originalFixed equality
  rw [equality]
  have estimate := (gainFor Q hQ bound (fun _ nonzero => nonzero) originalFixed).2
  simpa only [J, Real.norm_eq_abs] using estimate

end

end Boltzmann.Molecule.OutgoingOMixedCSignedRadonNikodymGain
