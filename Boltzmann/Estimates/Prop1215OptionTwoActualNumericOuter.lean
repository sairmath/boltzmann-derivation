module

public import Boltzmann.Estimates.Prop1215OptionTwoActualOuterTally
public import Boltzmann.Estimates.Prop1215ActualOuterSourceBudget

/-!
# The same actual outer Option 2 executions with their numerical cost

Use the source-derived original upper-tail and full-component budget for
the actual free-UP/fixed-DOWN execution on the complement of the printed
first cut. Its same literal original tally costs at most 20 C5^-1 rhoThird.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- The actual complementary outer execution keeps its literal source
tally and exact cost readers, now with the original numerical budget. -/
theorem q1215_option2_actual_outer_tally_numeric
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
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (constants : b1213ConstantRelations K sel.upper.layerBelow.val sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull)
    (lower : ThinLayer N.data.layers.bounds) (loHi : lower.Lt sel.upper.zetaU)
    (Y : Finset N.data.incidence.Atom) :
    let first := N.data.incidence.definition1214Option2CutFirst
      N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y
    let above := definition1214Option2CutAbove R sel.upper.zetaU
    let fixed := generalCutOutputData N.data N.wellFormed firstᶜᶜ false
    let wfFixed := generalCutOutputData_wellFormed N.data N.wellFormed firstᶜᶜ false
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed firstᶜᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ above)
    let up := generalCutOutputData fixed wfFixed B true
    let down := generalCutOutputData fixed wfFixed Bᶜᶜ false
    let upAtoms := generalCutOutputAtomEquiv fixed wfFixed B true
    let downAtoms := generalCutOutputAtomEquiv fixed wfFixed Bᶜᶜ false
    let upDecode := fun a : up.incidence.Atom => (upAtoms a).val
    let downDecode := fun a : down.incidence.Atom => (downAtoms a).val
    ∃ (upSteps : List (UpState up.incidence × Finset up.incidence.Atom))
        (upFin : UpState up.incidence) (upT : up.incidence.proposition1217Tally)
        (downFin : DownState down.incidence) (t f p : ℕ)
        (downT : down.incidence.proposition1217Tally)
        (P : fixed.incidence.proposition1217Run) (Q T : fixed.incidence.proposition1217Tally)
        (R : N.data.incidence.proposition1217Tally),
      up.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ upSteps upFin ∧ upFin.remaining = ∅ ∧
      upT.start = Finset.univ ∧ upT.steps = up.incidence.proposition1218UpCutSteps upSteps ∧
      down.incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ downFin t f p ∧ downFin.remaining = ∅ ∧
      downT.start = Finset.univ ∧ downT.fourCount = f ∧
      P.start = Finset.univ ∧ P.remaining = Bᶜ ∧
      P.steps = upT.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image upDecode), sa.2.image upDecode)) ∧
      Q.start = Bᶜ ∧ Q.steps = downT.steps.map (fun sa => (sa.1.image downDecode, sa.2.image downDecode)) ∧
      T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧
      T.fourCount = upT.fourCount + downT.fourCount ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      R.start = firstᶜ ∧ R.steps = T.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = T.fourCount ∧ R.thirtyThreeBCount = 0 ∧ R.fortyFourCount = 0 ∧
      R.fourCount ≤ N.data.incidence.bondComponentNumber above +
        (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
            N.data.incidence.degreeIn Finset.univ a = 4) ∧
          N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ firstᶜ)).card ∧
      (R.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
      (∀ sa ∈ R.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro first above fixed wfFixed atoms decode B up down upAtoms downAtoms upDecode downDecode
  obtain ⟨upSteps, upFin, upT, downFin, t, f, p, downT, P, Q, T, outer,
      upRun, upFinish, upStart, upRecorded, downRun, downFinish, downStart, downFour,
      pStart, pEnd, pSteps, qStart, qSteps, tStart, tSteps, cost, noB, no44,
      outerStart, outerSteps, outerFour, outerNoB, outerNo44, sourceCost, shapes⟩ :=
    q1215_option2_actual_outer_tally N.data N.wellFormed regular noTwo full R empty parent
      lower sel.upper.zetaU loHi Y
  have bound := q1215_actual_selected_outer_cost_bound M N member trace chosen budget R empty cap
    parent closed positive K reduction sel constants firstᶜ
  refine ⟨upSteps, upFin, upT, downFin, t, f, p, downT, P, Q, T, outer,
    upRun, upFinish, upStart, upRecorded, downRun, downFinish, downStart, downFour,
    pStart, pEnd, pSteps, qStart, qSteps, tStart, tSteps, cost, noB, no44,
    outerStart, outerSteps, outerFour, outerNoB, outerNo44, sourceCost, ?_, shapes⟩
  have castCost : (outer.fourCount : ℝ) ≤ (N.data.incidence.bondComponentNumber above : ℝ) +
      ((Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c, N.data.incidence.degreeIn Finset.univ a = 4) ∧
          N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ firstᶜ)).card : ℝ) := by exact_mod_cast sourceCost
  exact castCost.trans bound

end Boltzmann.HardSphere
