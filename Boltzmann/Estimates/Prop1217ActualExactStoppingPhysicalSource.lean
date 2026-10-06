module

public import Boltzmann.Estimates.Prop1217NoneSelectedLines
public import Boltzmann.Estimates.Prop1213ExactStoppingSelector
public import Boltzmann.Estimates.Prop1218ActualSelectedPhysicalSource
public import Boltzmann.Estimates.Prop1217ActualSomeLowerOriginalPhysical

/-!
# One actual physical source with exact stopping and the some-lower equation

Generate the original cutoff, actual O-deletion prefix, canonical thin
indices and Definition 12.12 upper selector once. Execute the original lower
stopping tests while preserving that same upper selection literally. Both selected boundary forests
and all thin source budgets are derived on that same N. Choose exactly
the original Definition 12.13 Y. The weak/nonweak dichotomy now supplies
a complete actual N tally with faithful history and (12.11), without
any weak-case or native remaining-alternative premise. The exact reason for the absent case, its literal exceptional-line count,
original Y capture and small-stop half-density are retained in the output. Original
physical Reduction 1 and the some-lower case remain explicit for the gain; this is not
closure of the absent-lower case or of every original operation theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualLayerThinFiberTransport
open scoped BigOperators

/-- The generated actual original physical source satisfies the entire
some-lower conclusion under the standing physical Reduction 1. Target
source, selector with its exact stopping reason, original Y, forests,
complete tally and history are constructed; no branch alternative or final gain is assumed. -/
theorem q1217_exists_actual_exact_stopping_physical_source
    {parameters : MoleculeData.Definition320Parameters} (original : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (full : original.data.IsFull)
    {dimension particles : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory dimension particles} {tau : ℝ≥0}
    (realization : AssociatedTopologicalReduction original.data epsilon gamma tau)
    (originalPresentations : original.data.incidence.Definition73AtomBranchPresentationFamily)
    (nongrazing : ∀ atom : original.data.incidence.Atom, original.data.incidence.atomKind atom = .O →
      contactNormalVelocityScalar (gamma (realization.events.eventTime atom))
        (realization.segmentPieceEquiv (original.data.incidence.maximalOvSegmentOf
          (original.data.incidence.portEdge (originalPresentations atom).bottomFirst))).1.particle
        (realization.segmentPieceEquiv (original.data.incidence.maximalOvSegmentOf
          (original.data.incidence.portEdge (originalPresentations atom).bottomSecond))).1.particle ≠ 0)
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction original.data.layers original.wellFormed.bondOrientation K)
    (positive : 0 < layerSelectionRho original.data.layers original.wellFormed.bondOrientation)
    (seven : 3 ≤ K.cSeven) (ten : 2 ≤ K.cTen)
    (top : K.cTwelve⁻¹ < K.cSeven⁻¹ ^ original.data.layers.bounds.ellHi)
    (thin : ∀ layer : AtomLayer original.data.layers.bounds,
      K.cSeven⁻¹ + K.cTen⁻¹ * K.cSeven ^ layer.val ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ below one : AtomLayer original.data.layers.bounds,
      below.val + 1 = one.val ∧
      K.cSeven⁻¹ ^ below.val * (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) ≤
        (layerSelectionCrossingCount original.data.layers below : ℝ) ∧
      (∀ layer : AtomLayer original.data.layers.bounds, one.val ≤ layer.val →
        (layerSelectionCrossingCount original.data.layers layer : ℝ) <
          K.cSeven⁻¹ ^ layer.val * (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ)) ∧
    let chosen := Finset.univ.filter (fun layer : AtomLayer original.data.layers.bounds => layer.val ≤ one.val)
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix original.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤
        (∑ layer ∈ chosen, original.data.incidence.recollisionNumber
          original.wellFormed.bondOrientation (original.data.layers.atomsAt layer)) ∧
      (∀ line : original.data.incidence.Line, N.labels (trace.lineEquiv line) = original.labels line) ∧
      ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
        (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
      let view := actualGlobalThinRefinement N.data N.wellFormed indices
      ∃ sel : Definition1212 N.data.layers N.wellFormed.bondOrientation view parameters.recollisionCap K,
      sel.upper.layerOne = AtomLayer.cast trace.bounds_eq one ∧
      (sel.zetaD = none ↔ sel.upper.layerBelow = N.data.layers.bounds.bottom ∨
        (sel.upper.vStar (layerSelectionLowestThin N.data.layers.bounds) : ℝ) ≤
          K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ)) ∧
      (∀ _absent : sel.zetaD = none,
        (sel.upper.lineSet \ c1215ConnectedSet sel.upper (layerSelectionLowestThin N.data.layers.bounds)).card +
          sel.upper.vStar (layerSelectionLowestThin N.data.layers.bounds) = sel.rhoThird ∧
        (∀ p ∈ sel.upper.lineSet \ c1215ConnectedSet sel.upper (layerSelectionLowestThin N.data.layers.bounds),
          ∀ a ∈ view.atomsThinIio sel.upper.zetaU, N.data.incidence.AtomOnLine a p →
            a ∈ proposition1213Y view N.wellFormed.bondOrientation
              (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet none sel.upper.zetaU) ∧
        (sel.upper.layerBelow ≠ N.data.layers.bounds.bottom → 2 * K.cFive⁻¹ ≤ 1 →
          (sel.rhoThird : ℝ) / 2 ≤
            ((sel.upper.lineSet \ c1215ConnectedSet sel.upper (layerSelectionLowestThin N.data.layers.bounds)).card : ℝ))) ∧
      ∀ _numericConstants : b1213ConstantRelations K sel.upper.layerBelow.val sel.upper.thinIndex
        (b1213Exponent sel) parameters.recollisionCap,
      ∀ _constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K,
      ∀ lower : ThinLayer N.data.layers.bounds, sel.zetaD = some lower →
      ∀ (d : ℕ) (originalD : original.data.incidence.SplittingData d)
        (presentations : original.data.incidence.Definition73AtomBranchPresentationFamily),
      (∀ atom, ((fun e => (originalD.x e, originalD.v e)), originalD.t) ∈
        (presentations atom).definition73RegularContactStateSet originalD.eps) →
      ∀ cTwo cThree cFour cEight : ℝ,
      cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
      (∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
        ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
          N.data.incidence.PieceIsThirtyThreeA H B →
            N.data.incidence.IsGoodPiece H B (q1218_actual_prefix_splittingData trace originalD)) →
      max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
        (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
          (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
          (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo →
      K.cFive ≤ cEight →
      b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight →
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
          (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) := by
  obtain ⟨below, one, adjacent, crossing, later,
    N, trace, completed, targetFull, regular, noTwo, count, labels, _physical,
    indices, empty, cap, _partition, _disjoint, parentOrder, _unchosen, forests,
    _components, _criterion, _bands, _convex, zero, _current, positiveFibers, _numeric,
    _selection, oldSel, oldCutoff, _oldUpper, _oldLower, _oldHandler⟩ :=
    q1218_exists_actual_selected_physical_equation_source original member full
      realization originalPresentations nongrazing K reduction positive seven ten top thin
  obtain ⟨sel, sameUpper, stopping⟩ := q1213_definition1212_with_exact_stopping oldSel.upper
  have sameCutoff : sel.upper.layerOne = AtomLayer.cast trace.bounds_eq one := by
    simpa only [sameUpper] using oldCutoff
  have exactStop : sel.zetaD = none ↔ sel.upper.layerBelow = N.data.layers.bounds.bottom ∨
      (sel.upper.vStar (layerSelectionLowestThin N.data.layers.bounds) : ℝ) ≤
        K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ) := by
    simpa only [sameUpper] using stopping
  obtain ⟨upperSelected, lowerSelected⟩ := q1213_actual_selected_layers_in_original_cutoff
    original N member trace K below one adjacent crossing later sel

  let chosen := Finset.univ.filter (fun layer : AtomLayer original.data.layers.bounds => layer.val ≤ one.val)
  refine ⟨below, one, adjacent, crossing, later, N, trace, completed, targetFull, regular, noTwo,
    count, labels, indices, sel, sameCutoff, exactStop, ?_, ?_⟩
  · intro absent
    refine ⟨q1217_none_selected_line_count sel absent, ?_, ?_⟩
    · exact fun p selected a middle onLine => q1217_none_selected_line_captured sel.upper cap p selected a middle onLine
    · intro nonbottom constant
      exact q1217_none_selected_line_half_density sel absent
        ((exactStop.mp absent).resolve_left nonbottom) constant
  · intro numericConstants constants lower lowerChosen d originalD presentations contact
      cTwo cThree cFour cEight threePower fourPower fivePower reductionOne large eightOrder scale
    let Y := proposition1213Y (actualGlobalThinRefinement N.data N.wellFormed indices)
      N.wellFormed.linePathWellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU
    have upperSame : AtomLayer.cast trace.bounds_eq
        (AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne) = sel.upper.layerOne := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    have lowerSame : AtomLayer.cast trace.bounds_eq
        (AtomLayer.cast trace.bounds_eq.symm lower.layer) = lower.layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    have upperForest := forests (AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne)
      upperSelected sel.upper.thinIndex
    have lowerForest := forests (AtomLayer.cast trace.bounds_eq.symm lower.layer)
      (lowerSelected lower lowerChosen) lower.index
    rw [upperSame] at upperForest
    rw [lowerSame] at lowerForest
    have zeroClosed : ∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed
          (actualGlobalThinRefinement N.data N.wellFormed indices) layer := by
      intro layer
      have same : AtomLayer.cast trace.bounds_eq (AtomLayer.cast trace.bounds_eq.symm layer) = layer := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      have actual := (zero (AtomLayer.cast trace.bounds_eq.symm layer)).1
      rw [same] at actual
      exact actual
    exact q1217_actual_some_lower_original_physical_equation original N member trace chosen count
      regular noTwo targetFull (actualGlobalThinRefinement N.data N.wellFormed indices)
      positiveFibers (fun layer => (zero layer).2) empty parentOrder zeroClosed lower Y K reduction cap sel
      numericConstants constants lowerChosen upperForest lowerForest rfl originalD cTwo cThree cFour cEight
      threePower fourPower fivePower reductionOne large eightOrder scale presentations contact
end Boltzmann.HardSphere
