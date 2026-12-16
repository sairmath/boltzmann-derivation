module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneUniformNumeric
public import Boltzmann.Estimates.Prop1217ActualSparseWitnessCoverage

/-!
# Original near/far density from only rhoThird fixed good witnesses

The actual geometry constructs one tally before every physical state.
Its original good/far count remains sufficient after truncating the good
count at rhoThird. The actual measurable sparse chooser supplies at least
that many genuine distinct good witnesses, so the original density and
far-factor payment hold with a controlled witness budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Truncating the good count at rho preserves the original quantitative
near/far density, including zero density and equality at the truncation. -/
theorem q1217_truncated_good_far_density (rho good far selected : ℕ)
    (density : (rho : ℝ) / 4 ≤ 16 * (good : ℝ) + 2 * (far : ℝ))
    (coverage : min rho good ≤ selected) :
    (rho : ℝ) / 4 ≤ 16 * (selected : ℝ) + 2 * (far : ℝ) := by
  by_cases small : good ≤ rho
  · rw [Nat.min_eq_right small] at coverage
    have bound : (good : ℝ) ≤ (selected : ℝ) := by exact_mod_cast coverage
    linarith
  · have order : rho ≤ good := by omega
    rw [Nat.min_eq_left order] at coverage
    have bound : (rho : ℝ) ≤ (selected : ℝ) := by exact_mod_cast coverage
    have nonnegative : (0 : ℝ) ≤ (far : ℝ) := Nat.cast_nonneg _
    have rhoNonnegative : (0 : ℝ) ≤ (rho : ℝ) := Nat.cast_nonneg _
    linarith

/-- One geometry-only actual cutting gives the original Four budgets and
uniform physical density using at most rhoThird genuine good witnesses. -/
theorem q1217_actual_half_none_uniform_sparse_numeric_tally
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
      let selected := q1217ActualSparseWitnessChoice nativeD T lower.rhoThird
        ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t)
      (lower.rhoThird : ℝ) / 4 ≤
        16 * (q1217SparseWitnessCount selected : ℝ) +
          2 * far.card ∧
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ far.card := by
  intro lowest Y A closed free
  obtain ⟨T, start, fourBudget, numeric, uniform⟩ :=
    q1217_actual_half_none_uniform_numeric_tally M N member trace chosenLayers budget R empty cap ordered
      zeroClosed positive zero sel lower absent five six reduction L layerCap thin hierarchy
      regular noTwo full forestUpper
  refine ⟨T, start, fourBudget, numeric, ?_⟩
  intro candidate d D small presentations contact reductionOne boundary far nativeD selected
  obtain ⟨density, payment⟩ := uniform candidate d D small presentations contact reductionOne boundary
  have coverage := (q1217_actual_sparse_witness_choice_coverage nativeD T lower.rhoThird
    ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t)).1
  change min lower.rhoThird (T.goodCount (q1217_actual_tally_splittingData nativeD T)) ≤
    q1217SparseWitnessCount selected at coverage
  exact ⟨q1217_truncated_good_far_density lower.rhoThird _ _ _ density coverage, payment⟩

end Boltzmann.HardSphere
