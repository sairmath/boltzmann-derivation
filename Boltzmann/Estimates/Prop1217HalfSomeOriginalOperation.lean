module

public import Boltzmann.Estimates.Prop1217HalfSomeOriginalCombinatorialCore
public import Boltzmann.Estimates.Prop1213HalfUniformOriginalConstants
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Estimates.Prop1217ActualPrefixTallyPhysical

/-!
# The original O-prefix followed by the same actual some-lower cutting

Read the supplied original physical variables through the genuine
O-deletion prefix, then run the proved some-lower dichotomy. The chosen
whole-N tally generates its own true final history. All original phase,
clock, layer and initial-link readers are exposed alongside (12.11).
Uniform global layer bounds and original constant powers supply both
shifted numerical records. The same literal cutting branch is legal after
this exact O-prefix and runs to its recorded final components.
There is no weak-count case or RemainingAlternative premise. The original
physical Reduction 1 on the current N remains the standing reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The complete some-lower tally has exact original physical readers,
its own actual history, all 33 good, no 44 and original-density (12.11).
Neither a weak-case hypothesis nor a native remaining alternative is an input. -/
theorem q1217_actual_half_some_original_operation
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (trace : ODeletionPrefix original.data N.data)
    (selectedLayers : Finset (AtomLayer original.data.layers.bounds))
    (stepBudget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      original.data.incidence.recollisionNumber original.wellFormed.bondOrientation (original.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer original.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (K : LayerSelectionConstants)
    (originalReduction : q1213OriginalReduction original K) (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (chosen : choice.zetaD = some lower)
    (seven : 2 ≤ K.cSeven) (six : 2 ≤ K.cSix)
    (L : ℕ) (layerCap : original.data.layers.bounds.ellHi ≤ L)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines N upper.boundary) upper.lineSet (some lower) upper.zetaU)
    {d : ℕ} (originalD : original.data.incidence.SplittingData d) (cTwo cThree cFour cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B (q1218_actual_prefix_splittingData trace originalD))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) * K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (presentations : original.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (originalD.x e, originalD.v e)), originalD.t) ∈
      (presentations atom).definition73RegularContactStateSet originalD.eps) :
    ∃ whole : N.data.incidence.proposition1217Tally,
      whole.start = Finset.univ ∧ whole.fortyFourCount = 0 ∧
      let actual := q1217_actual_prefix_tally_splittingData trace originalD whole
      actual.eps = originalD.eps ∧
        (∀ n, actual.t n = originalD.t (trace.retainedAtomEmbedding n)) ∧
        (∀ n, actual.layer n = originalD.layer (trace.retainedAtomEmbedding n)) ∧
        (∀ edge, (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) =
          (originalD.x edge, originalD.v edge)) ∧
        (∀ port, (actual.x (N.data.incidence.portEdge port), actual.v (N.data.incidence.portEdge port)) =
          (originalD.x (original.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
            originalD.v (original.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) ∧
        (∀ e f : N.data.incidence.BottomEnd, actual.initialLink e.val f.val ↔
          originalD.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
            ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
        (∀ A B, actual.precedesCut A B ↔ N.data.incidence.CutPrecedes
          (q1217StepsCutTree N.data.incidence whole.steps) A B) ∧
        (∀ sa ∈ whole.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
          N.data.incidence.portAtom p ∈ sa.2 ∧
            (N.data.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
              N.data.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) ∧
        (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
        proposition1217Equation1211 d (whole.goodCount actual) whole.fourCount
          (((cEight ^ 100) ^ 100) ^ 100)
          (original.definition71Rho : ℝ) ∧
        (∀ (V : Type) (restriction : Set V),
          let tree := OperationTree.ofCuts N.data.incidence V (whole.steps.map Prod.snd) 0
          let branch := OperationTree.branchOfCuts N.data.incidence V (whole.steps.map Prod.snd) 0
          let state : OperationTree.State N.data.incidence V :=
            ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
          tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
            branch.run state = ⟨q1217TallyComponents whole, restriction⟩) := by
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
  have currentCap : N.data.layers.bounds.ellHi ≤ L := by rwa [← trace.bounds_eq]
  obtain ⟨numericConstants, constants⟩ := q1213_half_uniform_original_constants lowest L currentCap
    upper choice six fiveThin sixGrowth sevenGrowth hierarchy cEight eightOrder scale tenPower twelvePower
  have actualScale := (q1213_half_scale_uniform lowest L currentCap upper choice).trans scale
  obtain ⟨whole, start, no44, _eps, _x, _v, _t, _links, _layers, _order, _ports, good, equation⟩ :=
    q1217_actual_half_some_original_combinatorial_core original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K originalReduction cap upper choice seven
      numericConstants constants chosen forestUpper forestLower sourceY
      (q1218_actual_prefix_splittingData trace originalD) cTwo cThree cFour cEight
      threePower fourPower fivePower reductionOne large eightOrder actualScale
  obtain ⟨eps, clocks, layers, links, order, ports⟩ := q1217_actual_prefix_tally_readers trace originalD whole
  obtain ⟨phase, portPhase⟩ := q1217_actual_prefix_tally_phase trace originalD whole presentations contact
  refine ⟨whole, start, no44, eps, clocks, layers, phase, portPhase, links, order, ports, good, equation, ?_⟩
  intro V restriction
  simpa only [start] using q1217_actual_tally_operation V whole restriction

end Boltzmann.HardSphere
