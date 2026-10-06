module

public import Boltzmann.Estimates.Prop1215ActualOuterSourceBudget
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandFullGoodGain

/-!
# The same whole physical composition has its numerical outer Four budget

Construct the actual complementary branch once from the actual thin band.
Retain its exact physical decoding, chronological lists, all original-D
33B goodness and the full physical good counter. Bound the SAME native
outer Four count by the actual source estimates, hence whole Four is at
most the supplied band's Four plus 20 C5^-1 rhoThird.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- One actual complementary construction combines the same band's
original-D good tally with its derived numerical outer Four cost. -/
theorem q1215_actual_selected_whole_good_composition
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
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset N.data.incidence.Atom, V ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ V →
        N.data.incidence.PieceIsThirtyThreeA V B → N.data.incidence.IsGoodPiece V B D) :
    let S := (R.atomsThinIcc lower sel.upper.zetaU)ᶜ
    let A := R.atomsThinIoi sel.upper.zetaU
    let band := generalCutOutputData N.data N.wellFormed Sᶜ true
    let fixed := generalCutOutputData N.data N.wellFormed Sᶜ false
    let bandAtoms := generalCutOutputAtomEquiv N.data N.wellFormed Sᶜ true
    let fixedAtoms := generalCutOutputAtomEquiv N.data N.wellFormed Sᶜ false
    let bandDecode := fun a : band.incidence.Atom => (bandAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed Sᶜ true D
    ∀ bandT : band.incidence.proposition1217Tally,
      bandT.start = Finset.univ → bandT.fortyFourCount = 0 →
      (∀ sa ∈ bandT.steps, band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        band.incidence.IsGoodPiece sa.1 sa.2 bandD) →
      ∃ (nativeT : fixed.incidence.proposition1217Tally)
          (P : N.data.incidence.proposition1217Run) (Q T : N.data.incidence.proposition1217Tally),
        nativeT.start = Finset.univ ∧ nativeT.thirtyThreeBCount = 0 ∧ nativeT.fortyFourCount = 0 ∧
        P.start = Finset.univ ∧ P.remaining = S ∧
        P.steps = bandT.steps.map (fun sa => (Finset.univ \ (Sᶜ \ sa.1.image bandDecode), sa.2.image bandDecode)) ∧
        Q.start = S ∧ Q.steps = nativeT.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
        Q.thirtyThreeBCount = 0 ∧ Q.fortyFourCount = 0 ∧
        T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧ T.fortyFourCount = 0 ∧
        T.fourCount = bandT.fourCount + nativeT.fourCount ∧
        nativeT.fourCount ≤ N.data.incidence.bondComponentNumber A +
          (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
            (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
              N.data.incidence.degreeIn Finset.univ a = 4) ∧
            N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
        (nativeT.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (T.fourCount : ℝ) ≤ (bandT.fourCount : ℝ) + 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          sa.2 ⊆ Sᶜ ∧ N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        (∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        bandT.steps.countP (fun sa => decide (band.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D ∧
        bandT.goodCount bandD ≤ T.goodCount D := by
  intro S A band fixed bandAtoms fixedAtoms bandDecode fixedDecode bandD bandT bandStart bandNo44 bandGoodB
  have loHi := ThinLayer.le_of_lt (b1213ZetaD_lt_zetaU sel lower selected)
  obtain ⟨_, _, inside, _⟩ := q1215_actual_thin_band_partition
    N.data.incidence R empty lower sel.upper.zetaU loHi
  obtain ⟨noTop, noBottom⟩ := q1215_actual_thin_band_no_fixed_sides
    N.data.incidence R N.wellFormed.linePathWellFormed full empty parent lower sel.upper.zetaU loHi
  have convex : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, ∀ c,
      Relation.TransGen N.data.incidence.Parent a c →
      Relation.TransGen N.data.incidence.Parent c b → c ∈ Sᶜ := by
    simpa only [S, compl_compl] using q1215_actual_thin_band_parent_convex
      N.data.incidence R empty parent lower sel.upper.zetaU
  obtain ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, no44, exactCost, nativeBudget,
    goodB, allGoodPairs, rawGain, fullGain⟩ :=
    q1215_actual_band_full_good_composition N.data N.wellFormed regular noTwo S A inside
      noTop noBottom convex D reductionOne bandT bandStart bandNo44 bandGoodB
  have sourceCost := q1215_actual_selected_outer_cost_bound M N member trace chosen budget R empty cap
    parent closed positive K reduction sel constants S
  have castBudget : (nativeT.fourCount : ℝ) ≤ (N.data.incidence.bondComponentNumber A : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) := by
    exact_mod_cast nativeBudget
  have numericCost := castBudget.trans sourceCost
  have wholeCost : (T.fourCount : ℝ) ≤ (bandT.fourCount : ℝ) + 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    rw [exactCost, Nat.cast_add]
    linarith
  exact ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, no44, exactCost, nativeBudget,
    numericCost, wholeCost, goodB, allGoodPairs, rawGain, fullGain⟩

end Boltzmann.HardSphere
