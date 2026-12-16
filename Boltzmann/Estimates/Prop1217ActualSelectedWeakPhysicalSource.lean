module

public import Boltzmann.Estimates.Prop1218ActualSelectedPhysicalSource
public import Boltzmann.Estimates.Prop1217OptionTwoActualOriginalPhysicalSource

/-!
# Generate the original selected source and its actual weak-branch equation

Choose the original physical cutoff, carry out the genuine O-deletion
refinement and construct its canonical thin selector on the same N.
The selected original lower layer belongs to the truly refined range,
so its forest and all numerical source laws are derived internally.
The small-G/large-weak-count branch then constructs one complete actual
Option 2 tally with the original physical readers and (12.11). No target
molecule, selector, lower forest, final tally or history oracle is an input.
The absent-lower and remaining-alternative branches remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualLayerThinFiberTransport
open scoped BigOperators

/-- Actual original physical source construction supplies the selected
weak branch, preserving one N, prefix, canonical thin view and selector
through the construction of the complete tally and its original gain. -/
theorem q1217_exists_actual_selected_weak_physical_equation_source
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
      ∀ _constants : b1213ConstantRelations K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) parameters.recollisionCap,
      ∀ lower : ThinLayer N.data.layers.bounds, sel.zetaD = some lower →
      ∀ Y : Finset N.data.incidence.Atom, Y ⊆ view.atomsThinIoo lower sel.upper.zetaU →
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (sel.rhoThird : ℝ) +
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          view lower sel.upper.zetaU Y : ℝ) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          view lower sel.upper.zetaU Y) ∧
      (∀ (d : ℕ) (originalD : original.data.incidence.SplittingData d)
          (presentations : original.data.incidence.Definition73AtomBranchPresentationFamily),
        (∀ atom, ((fun e => (originalD.x e, originalD.v e)), originalD.t) ∈
          (presentations atom).definition73RegularContactStateSet originalD.eps) →
        let actual := q1217_actual_prefix_tally_splittingData trace originalD T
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
            (q1217StepsCutTree N.data.incidence T.steps) A B) ∧
          (∀ sa ∈ T.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
            N.data.incidence.portAtom p ∈ sa.2 ∧
              (N.data.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
                N.data.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) ∧
          (∀ cTwo cThree cFour cEight : ℝ,
        cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
        max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo →
        K.cFive ≤ cEight →
        b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight →
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          view lower sel.upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (sel.rhoThird : ℝ) →
        cTwo⁻¹ * (sel.rhoThird : ℝ) ≤
          (N.data.incidence.definition1216WeakDegeneracyCount (q1218_actual_prefix_splittingData trace originalD)
            (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
              view lower sel.upper.zetaU Y) : ℝ) →
        proposition1217Equation1226 d
          (T.goodCount actual) T.fourCount cFour (sel.rhoThird : ℝ) ∧
        proposition1217Equation1211 d
          (T.goodCount actual) T.fourCount
          (((cEight ^ 100) ^ 100) ^ 100)
          (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ))) := by
  obtain ⟨below, one, adjacent, crossing, later,
    N, trace, completed, targetFull, regular, noTwo, count, labels, _physical,
    indices, empty, cap, _partition, _disjoint, parentOrder, _unchosen, forests,
    _components, _criterion, _bands, _convex, zero, _current, positiveFibers, _numeric,
    _selection, sel, sameCutoff, _upperSelected, lowerSelected, _oldHandler⟩ :=
    q1218_exists_actual_selected_physical_equation_source original member full
      realization originalPresentations nongrazing K reduction positive seven ten top thin
  let chosen := Finset.univ.filter (fun layer : AtomLayer original.data.layers.bounds => layer.val ≤ one.val)
  refine ⟨below, one, adjacent, crossing, later, N, trace, completed, targetFull, regular, noTwo,
    count, labels, indices, sel, sameCutoff, ?_⟩
  intro constants lower lowerChosen Y middle
  have lowerSame : AtomLayer.cast trace.bounds_eq
      (AtomLayer.cast trace.bounds_eq.symm lower.layer) = lower.layer := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
  have lowerForest := forests (AtomLayer.cast trace.bounds_eq.symm lower.layer)
    (lowerSelected lower lowerChosen) lower.index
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
  exact q1217_option2_actual_original_physical_equation_source original N member trace chosen count
    (actualGlobalThinRefinement N.data N.wellFormed indices) empty cap parentOrder zeroClosed
    positiveFibers (fun layer => (zero layer).2) K reduction sel constants lower lowerChosen
    regular noTwo targetFull Y middle lowerForest

end Boltzmann.HardSphere
