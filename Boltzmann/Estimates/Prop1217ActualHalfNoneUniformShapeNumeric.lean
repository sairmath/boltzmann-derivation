module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneUniformShapeNearCount
public import Boltzmann.Estimates.Prop1217ActualHalfNoneNumericTally

/-!
# The SAME actual permitted cutting has original numerical bounds

Preserve every recorded permitted shape on the actual geometry-only tally
while applying the original Four, near/far and reached-factor estimates.
The cutting and all shape facts remain before every physical state and
OWN candidate, and the original constants and density are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Original geometry constructs ONE complete cutting with the printed
Four bound and uniform physical near/far density and factor payment. -/
theorem q1217_actual_half_none_uniform_shape_numeric_tally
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
      (R.atomsAtThin sel.zetaU)) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (d : ℕ) (D : N.data.incidence.SplittingData d) (_small : D.eps ≤ 1)
    (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
    (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (_reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) → InitialLinkBoundaryConvention),
      let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
      let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
      (lower.rhoThird : ℝ) / 4 ≤
        16 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) +
          2 * far.card ∧
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ far.card := by
  intro lowest Y A closed free
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
  let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
  let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
  obtain ⟨T, start, fourBudget, shapes, nearAll⟩ := q1217_actual_half_none_uniform_shape_near_count
    N lowest regular noTwo full R empty ordered sel forestUpper
  have componentBudget := q1213_actual_half_none_four_budget M N member trace chosenLayers budget R empty cap
    ordered zeroClosed positive zero sel lower absent (by linarith) reduction L layerCap thin hierarchy
  have castBudget : (T.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) : ℝ) +
        (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) : ℝ) := by
    exact_mod_cast fourBudget
  have nonnegative : 0 ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive) (Nat.cast_nonneg _)
  have sourceReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have loss := q1217_half_none_exception_loss_quarter sel lower absent six sourceReduction L nativeCap thin
  refine ⟨T, start, fourBudget, by linarith, shapes, ?_⟩
  intro candidate d D small presentations contact reductionOne boundary far nativeD
  have nearCount := nearAll candidate d D presentations contact reductionOne
  have realNear : ((q1217ActualSupportedNearEdges N lowest A closed candidate entry D).card : ℝ) ≤
      8 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) := by
    exact_mod_cast nearCount
  have density := (q1217_actual_near_far_charge_density M N member trace chosenLayers budget R empty cap ordered
    sel lower absent five candidate D).2
  change (lower.rhoThird : ℝ) / 2 ≤
    2 * (((q1217ActualSupportedNearEdges N lowest A closed candidate entry D).card : ℝ) + far.card) +
      2 * (q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) : ℝ) +
      4 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) at density
  exact ⟨by linarith, q1217_actual_free_effective_far_payment N lowest A closed candidate D small boundary⟩

end Boltzmann.HardSphere
