module

public import Boltzmann.Estimates.Prop1217ActualNearFarChargeDensity

/-!
# One actual source tally carries both near gain and strict-far payment

Compose the actual source-created near tally, actual charge density and
original far-factor product bound. The SAME native physical D and tally
supply goodness and chronological history. All next-avoidance and original
recollision losses remain explicit; final numerical absorption is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Construct one actual complete tally, preserving its original Four
budget and deriving the joint good-count/far-count lower bound and far
product payment. No tally, history, charge count or gain is supplied. -/
theorem q1217_actual_half_none_near_far_tally
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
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
    let nextAvoidance := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (lower.rhoThird : ℝ) / 2 ≤
        16 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) +
          2 * far.card + 2 * nextAvoidance + 4 * total ∧
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ far.card := by
  intro lowest Y A closed free far nextAvoidance total nativeD
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
  let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
  let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
  obtain ⟨T, start, fourBudget, nearCount⟩ := q1217_actual_half_none_near_count
    N lowest regular noTwo full R empty ordered sel forestUpper candidate D presentations contact reductionOne
  have density := (q1217_actual_near_far_charge_density M N member trace chosenLayers budget R empty cap ordered
    sel lower absent five candidate D).2
  have realNear : ((q1217ActualSupportedNearEdges N lowest A closed candidate entry D).card : ℝ) ≤
      8 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) := by
    exact_mod_cast nearCount
  refine ⟨T, start, fourBudget, ?_, ?_⟩
  · change (lower.rhoThird : ℝ) / 2 ≤
      2 * (((q1217ActualSupportedNearEdges N lowest A closed candidate entry D).card : ℝ) + far.card) +
        2 * nextAvoidance + 4 * total at density
    linarith
  · exact q1217_actual_free_effective_far_payment N lowest A closed candidate D small boundary

end Boltzmann.HardSphere
