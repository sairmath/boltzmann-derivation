module

public import Boltzmann.Estimates.Prop1217NoneOriginalCombinatorialCore
public import Boltzmann.Estimates.Prop1217ActualPrefixTallyPhysical
public import Boltzmann.Estimates.Prop1217ActualTallyOperation

/-!
# Original O-prefix followed by the same actual none-branch cutting

Compose the given actual certified O surgeries with the legal cutting of
the very same complete tally. Retain original phase/clock/link readers,
actual cut history and original full-rho gain for every OWN candidate.
The native good relation stays explicit; original initial links are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open scoped BigOperators

theorem q1217_actual_half_none_original_operation
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zeroClosed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1) (six : 32 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B (q1218_actual_prefix_splittingData trace originalD))
    (cTwo cThree cFour cEight : ℝ) (threePower : cThree = cTwo ^ 100)
    (fourPower : cFour = cThree ^ 100) (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (originalD.x e, originalD.v e)), originalD.t) ∈
      (presentations atom).definition73RegularContactStateSet originalD.eps) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 6 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      let actual := q1217_actual_prefix_tally_splittingData trace originalD T
      actual.eps = originalD.eps ∧
        (∀ n, actual.t n = originalD.t (trace.retainedAtomEmbedding n)) ∧
        (∀ n, actual.layer n = originalD.layer (trace.retainedAtomEmbedding n)) ∧
        (∀ edge, (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) =
          (originalD.x edge, originalD.v edge)) ∧
        (∀ port, (actual.x (N.data.incidence.portEdge port), actual.v (N.data.incidence.portEdge port)) =
          (originalD.x (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
            originalD.v (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) ∧
        (∀ e f : N.data.incidence.BottomEnd, actual.initialLink e.val f.val ↔
          originalD.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
            ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
        (∀ A B, actual.precedesCut A B ↔ N.data.incidence.CutPrecedes
          (q1217StepsCutTree N.data.incidence T.steps) A B) ∧
        (∀ sa ∈ T.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
          N.data.incidence.portAtom p ∈ sa.2 ∧
            (N.data.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
              N.data.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) ∧
        (∀ (V : Type) (restriction : Set V),
          let tree := OperationTree.ofCuts N.data.incidence V (T.steps.map Prod.snd) 0
          let branch := OperationTree.branchOfCuts N.data.incidence V (T.steps.map Prod.snd) 0
          let state : OperationTree.State N.data.incidence V :=
            ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
          tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
            branch.run state = ⟨q1217TallyComponents T, restriction⟩) ∧
        ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
          let links := q1217Remark102Links N.data.incidence
            (initialLinkReplacementBottomPairs N lowest candidate)
          let good := q1217Remark102GoodCount (q1218_actual_prefix_splittingData trace originalD) T links
          (∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
            N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
          (lower.rhoThird : ℝ) / 64 ≤ (good : ℝ) ∧
          proposition1217Equation1226 d good T.fourCount cFour (lower.rhoThird : ℝ) ∧
          proposition1217Equation1211 d good T.fourCount (((cEight ^ 100) ^ 100) ^ 100)
            (M.definition71Rho : ℝ) := by
  intro lowest
  obtain ⟨T, start, no44, four, _eps, _x, _v, _t, _links, _layers, _order, _ports, candidates⟩ :=
    q1217_actual_half_none_original_combinatorial_core M N member trace chosenLayers budget R empty cap
      ordered zeroClosed positive zero sel lower absent five six reduction L layerCap thin hierarchy
      regular noTwo full forestUpper (q1218_actual_prefix_splittingData trace originalD) reductionOne
      cTwo cThree cFour cEight threePower fourPower fivePower large eightOrder scale twelvePower
  obtain ⟨eps, clocks, layers, links, order, ports⟩ := q1217_actual_prefix_tally_readers trace originalD T
  obtain ⟨phase, portPhase⟩ := q1217_actual_prefix_tally_phase trace originalD T presentations contact
  refine ⟨T, start, no44, four, eps, clocks, layers, phase, portPhase, links, order, ports, ?_, candidates⟩
  intro V restriction
  simpa only [start] using q1217_actual_tally_operation V T restriction

end Boltzmann.HardSphere
