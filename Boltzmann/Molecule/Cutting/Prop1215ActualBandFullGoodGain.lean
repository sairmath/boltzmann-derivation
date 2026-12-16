module

public import Boltzmann.Molecule.Cutting.Prop1215ActualBandOriginalGoodGain
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOriginalGoodCount

/-!
# The same whole band composition preserves its full physical good count

The earlier composition's native branches, literal chronological lists,
original D and exact Four/source cost are unchanged. In addition to its
raw pair gain, transport every physical good band step, including Good3
and Good4, and count that same original prefix inside the same whole T.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual native band's full physical good count survives in the
same source-generated complete whole tally under the original D. -/
theorem q1215_actual_band_full_good_composition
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
        bandT.steps.countP (fun sa => decide (band.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D ∧
        bandT.goodCount bandD ≤ T.goodCount D := by
  intro band fixed bandAtoms fixedAtoms bandDecode fixedDecode bandD bandT bandStart bandNo44 bandGoodB
  obtain ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, no44, cost, nativeBudget,
    goodB, allGoodPairs, rawGain⟩ :=
    q1215_actual_band_original_good_composition data wf regular noTwo S A inside
      sourceNoTop sourceNoBottom convex D reductionOne bandT bandStart bandNo44 bandGoodB
  have nativeGain := p1218_actual_free_replay_original_goodCount data wf regular Sᶜ
    convex D reductionOne bandT P bandNo44 pSteps
  have prefixGain : P.goodCount D ≤ T.goodCount D := by
    change P.steps.countP (fun sa => decide (data.incidence.IsGoodPiece sa.1 sa.2 D)) ≤
      T.steps.countP (fun sa => decide (data.incidence.IsGoodPiece sa.1 sa.2 D))
    rw [tSteps, List.countP_append]
    exact Nat.le_add_right _ _
  exact ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, no44, cost, nativeBudget,
    goodB, allGoodPairs, rawGain, nativeGain.trans prefixGain⟩

end Boltzmann.Molecule.RawIncidence
