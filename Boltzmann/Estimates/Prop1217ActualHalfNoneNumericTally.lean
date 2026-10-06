module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneAbsorbedTally
public import Boltzmann.Estimates.Prop1213ActualHalfNoneFourBudget

/-!
# One actual tally with the original numerical Four cost and near/far gain

Use the source-derived outside-plus-upper component budget on the SAME
actual tally that supplies the joint good/far density and physical far
product. The full original rho, physical splitting data, actual history,
and boundary convention are unchanged. Neither final count is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Original source laws construct the actual none-band tally with its
printed Four bound and the proved joint good/far density and payment. -/
theorem q1217_actual_half_none_numeric_tally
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
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (D : N.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) → InitialLinkBoundaryConvention) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (lower.rhoThird : ℝ) / 4 ≤
        16 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) +
          2 * far.card ∧
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ far.card := by
  intro lowest Y A closed free far nativeD
  obtain ⟨T, start, fourBudget, counts, payment⟩ := q1217_actual_half_none_absorbed_tally
    M N member trace chosenLayers budget R empty cap ordered sel lower absent five six reduction L layerCap thin
      candidate regular noTwo full forestUpper D small presentations contact reductionOne boundary
  have componentBudget := q1213_actual_half_none_four_budget M N member trace chosenLayers budget R empty cap
    ordered zeroClosed positive zero sel lower absent (by linarith) reduction L layerCap thin hierarchy
  have castBudget : (T.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) : ℝ) +
        (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) : ℝ) := by
    exact_mod_cast fourBudget
  have nonnegative : 0 ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive) (Nat.cast_nonneg _)
  exact ⟨T, start, fourBudget, by linarith, counts, payment⟩

end Boltzmann.HardSphere
