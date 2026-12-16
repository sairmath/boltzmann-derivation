module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneNearFarTally
public import Boltzmann.Estimates.Prop1217ActualHalfNoneExceptionLoss

/-!
# Absorb actual source exceptions in the same near/far tally

Transport the original full-rho Reduction1 through the SAME O-prefix.
The original selector-existence hierarchy absorbs next avoidance and
recollisions. The resulting actual tally has rhoThird/4 controlled by
its good and strict-far counts, retaining the original Four budget and
physical far-factor payment. No final counting inequality is assumed.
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
theorem q1217_actual_half_none_absorbed_tally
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
    (five : 2 * K.cFive⁻¹ ≤ 1) (six : 32 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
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
      (lower.rhoThird : ℝ) / 4 ≤
        16 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) +
          2 * far.card ∧
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ far.card := by
  intro lowest Y A closed free far nativeD
  obtain ⟨T, start, fourBudget, counts, payment⟩ := q1217_actual_half_none_near_far_tally
    M N member trace chosenLayers budget R empty cap ordered sel lower absent five candidate
      regular noTwo full forestUpper D small presentations contact reductionOne boundary
  have sourceReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have loss := q1217_half_none_exception_loss_quarter sel lower absent six sourceReduction L nativeCap thin
  refine ⟨T, start, fourBudget, ?_, payment⟩
  change (lower.rhoThird : ℝ) / 2 ≤
    16 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) + 2 * far.card +
      2 * (q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) : ℝ) +
      4 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) at counts
  linarith

end Boltzmann.HardSphere
