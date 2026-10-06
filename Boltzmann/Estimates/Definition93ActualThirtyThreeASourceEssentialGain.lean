module

public import Boltzmann.Estimates.Definition93ActualThirtyThreeASignedNativeGain
public import Boltzmann.Estimates.Definition93NativeSourceBoundedRepresentative

/-!
# Actual whole33A gain with the intrinsic native-source input norm



Locked arXiv:2408.07818v3, Definition7.3 printed64 and complete
Proposition9.3(1) printed78--79. The existing actual-geometry native signed
RN estimate no longer requires a chosen globally pointwise bound B.
A measurable representative bounded by the SAME source's L-infinity norm
is constructed without changing either signed weighted source measure.
Its zeros preserve all original pointwise support and paper-case inputs.

The input norm is explicitly with respect to the original scheduled
regular joint measure, NOT ambient phase/time volume. No restriction of
ambient null sets to the singular source, physical Delta identification,
every-fiber identity, or full Proposition9.3/Section6 closure is asserted.
The original fixed ports are still chosen before dimension, analytic
parameters, test and arbitrary original presentation family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeASourceEssentialGain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual whole33A native estimate depends on the intrinsic input
essential norm, not an independently supplied global bound. -/
theorem exists_original_fixed_ports_native_input_norm_gain
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7) :
    ∃ (F G : data.incidence.Atom) (firstPort secondPort : data.incidence.Port),
      F ≠ G ∧ (∀ atom : data.incidence.Atom, atom = F ∨ atom = G) ∧
      data.incidence.portAtom firstPort = F ∧ data.incidence.portAtom secondPort = G ∧
      data.incidence.edgeForm (data.incidence.portEdge firstPort) = .nonemptyEnd .fixed ∧
      data.incidence.edgeForm (data.incidence.portEdge secondPort) = .nonemptyEnd .fixed ∧
      data.incidence.portEdge firstPort ≠ data.incidence.portEdge secondPort ∧
      (∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges ↔
        edge = data.incidence.portEdge firstPort ∨ edge = data.incidence.portEdge secondPort) ∧
      ∀ (d : ℕ)
        (originalPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hd2 : 2 ≤ d) (epsilon : ℝ) (_he : 0 < epsilon) (tau : PositiveLayerWidth)
        (_hsmall : epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d data.layers.bounds.ellHi (tau.1 : ℝ))
        (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
        (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (_hQ : Measurable Q)
        (_hMem : MemLp Q ∞
          (schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon))
        (_support : ∀ state, Q state ≠ 0 →
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
        (_paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
          ∀ state, Q state ≠ 0 →
            (epsilon ^ (1 - upsilon) ≤
              max ‖(state.1 (data.incidence.portEdge firstPort)).1 -
                  (state.1 (data.incidence.portEdge secondPort)).1‖
                ‖(state.1 (data.incidence.portEdge firstPort)).2 -
                  (state.1 (data.incidence.portEdge secondPort)).2‖ ∨
              epsilon ^ upsilon ≤ |state.2 F - state.2 G|)),
      let originalSource := schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon
      let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
      let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        definition73RestrictFixedPhase d data.incidence state.1
      let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
      let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
      let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
      let RQ := fun originalFixed => factor *
        ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
          (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
      Measurable RQ ∧ eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (lpNorm Q ∞ originalSource * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom,
      secondAtom, firstFixed, secondFixed, fixedDifferent, fixedShape, estimate⟩ :=
    ActualThirtyThreeASignedNativeGain.exists_original_fixed_ports_signed_native_gain
      data wellFormed regular shape seven
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom,
    secondAtom, firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d originalPresentations schedule hd2 epsilon he tau hsmall
    upsilon hupsilon Cstar Q hQ hMem support paperCases
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let source := schedule.definition73ScheduledRegularJointMeasure
    (d := d) originalPresentations epsilon
  let B := lpNorm Q ∞ source
  obtain ⟨representative, measurableRepresentative, zeroRepresentative,
      boundedRepresentative, _sameAE, samePositive, sameNegative⟩ :=
    NativeSourceBoundedRepresentative.exists_measurable_lpNorm_bounded_representative
      source Q hQ hMem
  have nonzeroOriginal (state : Original) (h : representative state ≠ 0) :
      Q state ≠ 0 := by
    intro hz
    exact h (zeroRepresentative state hz)
  have representativeSupport : ∀ state : Original, representative state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau :=
    fun state h => support state (nonzeroOriginal state h)
  have representativeCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ state : Original, representative state ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(state.1 (data.incidence.portEdge firstPort)).1 -
              (state.1 (data.incidence.portEdge secondPort)).1‖
            ‖(state.1 (data.incidence.portEdge firstPort)).2 -
              (state.1 (data.incidence.portEdge secondPort)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|) := by
    rcases paperCases with layers | cases
    · exact Or.inl layers
    · exact Or.inr (fun state h => cases state (nonzeroOriginal state h))
  have result := estimate d originalPresentations schedule hd2 epsilon he tau hsmall
    upsilon hupsilon Cstar representative measurableRepresentative B lpNorm_nonneg
    boundedRepresentative representativeSupport representativeCases
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let boundaryVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let signedRN := fun test : Original → ℝ =>
    let positive := (source.withDensity (fun state => ENNReal.ofReal (test state))).map reader
    let negative := (source.withDensity (fun state => ENNReal.ofReal (-test state))).map reader
    fun fixed : Boundary => factor *
      ((positive.rnDeriv boundaryVolume fixed).toReal -
        (negative.rnDeriv boundaryVolume fixed).toReal)
  have sameRN : signedRN representative = signedRN Q := by
    dsimp only [signedRN]
    rw [samePositive, sameNegative]
  change Measurable (signedRN representative) ∧
    eLpNorm (signedRN representative) ∞ boundaryVolume ≤
      ENNReal.ofReal (B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) at result
  change Measurable (signedRN Q) ∧
    eLpNorm (signedRN Q) ∞ boundaryVolume ≤
      ENNReal.ofReal (B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3))
  rw [sameRN] at result
  exact result

end

end Boltzmann.Molecule.ActualThirtyThreeASourceEssentialGain
