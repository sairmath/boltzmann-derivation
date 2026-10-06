module

public import Boltzmann.Estimates.Prop1217OptionTwoActualEquation1211
public import Boltzmann.Estimates.Prop1217ActualPrefixTallyPhysical

/-!
# Original pre-deletion physical source supplies the actual weak-branch gain

One complete actual N tally is selected before the original M physical
variables. The real O-deletion prefix reads those variables into N and
the very same tally supplies both history fields. Every original edge
phase, retained clock/layer and original initial link is read exactly;
the weak branch then gives (12.11) at the original M density. There is no
free choice of target physical data and no external history premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Original regular physical data, transported along this very prefix,
supports the same actual complete tally and original-density weak-branch
gain, with exact physical and generated-history correspondence exposed. -/
theorem q1217_option2_actual_original_physical_equation_source
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (constants : b1213ConstantRelations K sel.upper.layerBelow.val sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap)
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull)
    (Y : Finset N.data.incidence.Atom) (yMiddle : Y ⊆ R.atomsThinIoo lower sel.upper.zetaU)
    (forest : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (sel.rhoThird : ℝ) +
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y : ℝ) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y) ∧
      (∀ (d : ℕ) (originalD : M.data.incidence.SplittingData d)
          (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily),
        (∀ atom, ((fun e => (originalD.x e, originalD.v e)), originalD.t) ∈
          (presentations atom).definition73RegularContactStateSet originalD.eps) →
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
          (∀ cTwo cThree cFour cEight : ℝ,
        cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
        max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo →
        K.cFive ≤ cEight →
        b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight →
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (sel.rhoThird : ℝ) →
        cTwo⁻¹ * (sel.rhoThird : ℝ) ≤
          (N.data.incidence.definition1216WeakDegeneracyCount (q1218_actual_prefix_splittingData trace originalD)
            (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
              R lower sel.upper.zetaU Y) : ℝ) →
        proposition1217Equation1226 d
          (T.goodCount actual) T.fourCount cFour (sel.rhoThird : ℝ) ∧
        proposition1217Equation1211 d
          (T.goodCount actual) T.fourCount
          (((cEight ^ 100) ^ 100) ^ 100)
          (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ))) := by
  obtain ⟨T, start, noB, no44, four, region, gain⟩ :=
    q1217_option2_actual_original_equation1211 M N member trace chosen budget R empty cap
      parent closed positive zero K reduction sel constants lower selected regular noTwo full Y yMiddle forest
  refine ⟨T, start, noB, no44, four, region, ?_⟩
  intro d originalD presentations contact
  obtain ⟨eps, clocks, layers, links, order, ports⟩ := q1217_actual_prefix_tally_readers trace originalD T
  obtain ⟨phase, portPhase⟩ := q1217_actual_prefix_tally_phase trace originalD T presentations contact
  refine ⟨eps, clocks, layers, phase, portPhase, links, order, ports, ?_⟩
  exact gain d (q1218_actual_prefix_splittingData trace originalD)

end Boltzmann.HardSphere
