module

public import Boltzmann.Estimates.Prop1217HalfSomeOriginalOperation
public import Boltzmann.Estimates.Prop1217HalfNoneOriginalOperation

/-!
# The original combinatorial operation in both lower-choice branches

The actual half selector is exhausted by none/some. Both branches retain
the same original O-prefix and construct a complete legal cutting with
exact final components, original physical readers and genuine history.
The none branch openly counts good pieces using the OWN relation of
Remark 10.2; the some branch uses original good pieces. Both give the
printed original full-rho/C11 gain and all33 pieces are physically good.
Uniform original constants supply the shifted numerical input internally.
This is the core combinatorial operation; no integral extension is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open scoped BigOperators

theorem q1217_actual_original_combinatorial_operation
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
    (K : LayerSelectionConstants)
    (originalReduction : q1213OriginalReduction original K) (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper)
    (seven : 2 ≤ K.cSeven) (six : 32 ≤ K.cSix)
    (L : ℕ) (layerCap : original.data.layers.bounds.ellHi ≤ L)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin upper.zetaU))
    (forestLower : ∀ lower, choice.zetaD = some lower →
      N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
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
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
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
        (∀ (V : Type) (restriction : Set V),
          let tree := OperationTree.ofCuts N.data.incidence V (whole.steps.map Prod.snd) 0
          let branch := OperationTree.branchOfCuts N.data.incidence V (whole.steps.map Prod.snd) 0
          let state : OperationTree.State N.data.incidence V :=
            ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
          tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
            branch.run state = ⟨q1217TallyComponents whole, restriction⟩) ∧
        ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
          let links := q1217Remark102Links N.data.incidence
            (initialLinkReplacementBottomPairs N lowest candidate)
          (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
            N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
          (choice.zetaD = none →
            proposition1217Equation1211 d
              (q1217Remark102GoodCount (q1218_actual_prefix_splittingData trace originalD) whole links)
              whole.fourCount (((cEight ^ 100) ^ 100) ^ 100) (original.definition71Rho : ℝ)) ∧
          (choice.zetaD ≠ none →
            proposition1217Equation1211 d (whole.goodCount actual) whole.fourCount
              (((cEight ^ 100) ^ 100) ^ 100) (original.definition71Rho : ℝ)) := by
  intro lowest
  have weakLarge := (le_max_left _ _).trans large
  cases selected : choice.zetaD with
  | none =>
    have cTwoLarge : 2 ≤ cTwo := (le_max_left _ _).trans weakLarge
    have one : 1 ≤ cTwo := le_trans (by norm_num) cTwoLarge
    have powerOne : 1 ≤ cTwo ^ 100 := one_le_pow₀ one
    have powerTwo : 1 ≤ (cTwo ^ 100) ^ 100 := one_le_pow₀ powerOne
    have fiveLarge : 2 ≤ K.cFive := by
      rw [fivePower, fourPower, threePower]
      exact cTwoLarge.trans ((le_self_pow₀ one (by norm_num)).trans
        ((le_self_pow₀ powerOne (by norm_num)).trans (le_self_pow₀ powerTwo (by norm_num))))
    have five : 2 * K.cFive⁻¹ ≤ 1 := by
      have bound := inv_anti₀ (by norm_num : (0 : ℝ) < 2) fiveLarge
      norm_num at bound
      linarith
    obtain ⟨whole, start, no44, _four, eps, clocks, layers, phase, portPhase, links, order, ports,
      operation, gains⟩ := q1217_actual_half_none_original_operation original N member trace selectedLayers
        stepBudget R empty cap parent closed positive zeroFiber upper choice selected five six
        originalReduction L layerCap thin hierarchy regular noTwo full forestUpper originalD reductionOne
        cTwo cThree cFour cEight threePower fourPower fivePower weakLarge eightOrder scale twelvePower
        presentations contact
    refine ⟨whole, start, no44, eps, clocks, layers, phase, portPhase, links, order, ports, operation, ?_⟩
    intro candidate
    obtain ⟨good, _count, _localGain, equation⟩ := gains candidate
    exact ⟨good, fun _ => equation, fun absent => False.elim (absent rfl)⟩
  | some lower =>
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N upper.boundary) upper.lineSet (some lower) upper.zetaU
    obtain ⟨whole, start, no44, eps, clocks, layers, phase, portPhase, links, order, ports,
      good, equation, operation⟩ := q1217_actual_half_some_original_operation original N member trace selectedLayers
        stepBudget regular noTwo full R positive zeroFiber empty parent closed lower Y K originalReduction cap
        upper choice selected seven (le_trans (by norm_num) six) L layerCap fiveThin sixGrowth sevenGrowth hierarchy
        forestUpper (forestLower lower selected) rfl originalD cTwo cThree cFour cEight
        threePower fourPower fivePower reductionOne large eightOrder scale tenPower twelvePower presentations contact
    refine ⟨whole, start, no44, eps, clocks, layers, phase, portPhase, links, order, ports, operation, ?_⟩
    intro candidate
    refine ⟨good, ?_, fun _ => equation⟩
    intro absent
    cases absent

end Boltzmann.HardSphere
