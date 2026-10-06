module

public import Boltzmann.Molecule.Cutting.Prop1215ActualBandComposition
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeReplayGoodB

/-!
# The same outer band composition has goodness under the original D

Generate the physical complementary branch exactly once. Transport the
supplied band's Good33B witnesses using the actual physical reader of D
and its literal replay. Original Reduction 1 handles original 33A pieces.
The same original whole tally therefore has good 33B, and all the band's
actual 33 pieces contribute to its original-D good counter, with the
source-derived complementary Four charge and exact chronological lists.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The source-generated band composition retains physical 33B goodness
under the original D; original Reduction 1 turns its raw pair gain into
the good count of this same complete whole tally. -/
theorem q1215_actual_band_original_good_composition
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S A)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn (S \ A) (S \ A))
    (convex : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ Sᶜ)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ Finset.univ →
      ∀ B : Finset data.incidence.Atom, B ⊆ V →
        data.incidence.PieceIsThirtyThreeA V B → data.incidence.IsGoodPiece V B D) :
    let band := generalCutOutputData data wf Sᶜ true
    let fixed := generalCutOutputData data wf Sᶜ false
    let bandAtoms := generalCutOutputAtomEquiv data wf Sᶜ true
    let fixedAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let bandDecode := fun a : band.incidence.Atom => (bandAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    let bandD := p1218_actual_output_splittingData data wf Sᶜ true D
    ∀ bandT : band.incidence.proposition1217Tally,
      bandT.start = Finset.univ → bandT.fortyFourCount = 0 →
      (∀ sa ∈ bandT.steps, band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        band.incidence.IsGoodPiece sa.1 sa.2 bandD) →
      ∃ (nativeT : fixed.incidence.proposition1217Tally)
          (P : data.incidence.proposition1217Run) (Q T : data.incidence.proposition1217Tally),
        nativeT.start = Finset.univ ∧ nativeT.thirtyThreeBCount = 0 ∧ nativeT.fortyFourCount = 0 ∧
        P.start = Finset.univ ∧ P.remaining = S ∧
        P.steps = bandT.steps.map (fun sa => (Finset.univ \ (Sᶜ \ sa.1.image bandDecode), sa.2.image bandDecode)) ∧
        Q.start = S ∧ Q.steps = nativeT.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
        Q.thirtyThreeBCount = 0 ∧ Q.fortyFourCount = 0 ∧
        T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧ T.fortyFourCount = 0 ∧
        T.fourCount = bandT.fourCount + nativeT.fourCount ∧
        nativeT.fourCount ≤ data.incidence.bondComponentNumber A +
          (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
            (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
              data.incidence.degreeIn Finset.univ a = 4) ∧
            data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          sa.2 ⊆ Sᶜ ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        bandT.steps.countP (fun sa => decide (band.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D := by
  intro band fixed bandAtoms fixedAtoms bandDecode fixedDecode bandD bandT bandStart bandNo44 bandGoodB
  obtain ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, _initial, no44, cost, nativeBudget,
    _wholeBudget, gain, _shapes, located⟩ :=
    q1215_actual_band_source_composition data wf regular noTwo S A inside sourceNoTop sourceNoBottom
      bandT bandStart bandNo44
  have pGoodB := p1218_actual_free_replay_original_goodB data wf regular Sᶜ convex D
    bandT P bandNo44 pSteps bandGoodB
  have originalGoodB : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
      data.incidence.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    exact pGoodB sa (located sa member shape).1 shape
  have allGood : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
      data.incidence.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    by_cases typeA : data.incidence.PieceIsThirtyThreeA sa.1 sa.2
    · exact reductionOne sa.1 (Finset.subset_univ _) sa.2 (T.piece_subset sa member) typeA
    · exact originalGoodB sa member ⟨shape, typeA⟩
  have pairGood : T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
      T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    exact decide_eq_true (allGood sa member (of_decide_eq_true shape))
  exact ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, no44, cost, nativeBudget,
    fun sa member shape => ⟨(located sa member shape).2, originalGoodB sa member shape⟩,
    allGood, gain.trans pairGood⟩

end Boltzmann.Molecule.RawIncidence
