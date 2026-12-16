module

public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentUpDownComposition
public import Boltzmann.Molecule.Cutting.Prop1218ActualCutTallyComposition

/-!
# Replay the initial band cut and its generated complementary UP/DOWN branch

Keep the supplied actual free-band tally. Generate the complementary
physical UP/DOWN branch once from original source geometry, then replay
the band first and the fixed complement afterwards. This produces one
original whole complete tally with exact additive Four cost, an original
component source budget for the complement, and preservation of the
band's actual 33 count. Original 33B pieces can occur only in the decoded
band. Their physical goodness remains a separate requirement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- An actual free band and its source-generated complementary branch
compose into one literal original whole tally. No complement run or
numerical output budget is assumed. -/
theorem q1215_actual_band_source_composition
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S A)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn (S \ A) (S \ A)) :
    let band := generalCutOutputData data wf Sᶜ true
    let fixed := generalCutOutputData data wf Sᶜ false
    let bandAtoms := generalCutOutputAtomEquiv data wf Sᶜ true
    let fixedAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let bandDecode := fun a : band.incidence.Atom => (bandAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    ∀ bandT : band.incidence.proposition1217Tally,
      bandT.start = Finset.univ → bandT.fortyFourCount = 0 →
      ∃ (nativeT : fixed.incidence.proposition1217Tally)
          (P : data.incidence.proposition1217Run) (Q T : data.incidence.proposition1217Tally),
        nativeT.start = Finset.univ ∧ nativeT.thirtyThreeBCount = 0 ∧ nativeT.fortyFourCount = 0 ∧
        P.start = Finset.univ ∧ P.remaining = S ∧
        P.steps = bandT.steps.map (fun sa => (Finset.univ \ (Sᶜ \ sa.1.image bandDecode), sa.2.image bandDecode)) ∧
        Q.start = S ∧ Q.steps = nativeT.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
        Q.thirtyThreeBCount = 0 ∧ Q.fortyFourCount = 0 ∧
        T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧
        T.steps.take P.steps.length = P.steps ∧ T.fortyFourCount = 0 ∧
        T.fourCount = bandT.fourCount + nativeT.fourCount ∧
        nativeT.fourCount ≤ data.incidence.bondComponentNumber A +
          (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
            (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
              data.incidence.degreeIn Finset.univ a = 4) ∧
            data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
        T.fourCount ≤ bandT.fourCount + data.incidence.bondComponentNumber A +
          (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
            (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
              data.incidence.degreeIn Finset.univ a = 4) ∧
            data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
        bandT.steps.countP (fun sa => decide (band.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
          data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa ∈ P.steps ∧ sa.2 ⊆ Sᶜ) := by
  intro band fixed bandAtoms fixedAtoms bandDecode fixedDecode bandT bandStart bandNo44
  obtain ⟨_upSteps, _upFin, _upT, _downFin, _t, _f, _p, _downT, _P, _Q, nativeT, R,
    _upRun, _upEmpty, _upStart, _recorded, _downRun, _downEmpty, _downStart, _downFour,
    _pStart, _pEnd, _pSteps, _qStart, _qSteps, nativeStart, _nativeSteps, _cost, nativeNoB, nativeNo44,
    _rStart, _rSteps, rFour, _rNoB, _rNo44, sourceBudget, _rShapes⟩ :=
    q1215_actual_current_up_down_source_tally data wf regular noTwo S A inside sourceNoTop sourceNoBottom
  have nativeBudget := rFour.symm.le.trans sourceBudget
  obtain ⟨P, Q, T, pStart, pEnd, pSteps, qStart, qSteps, qNoB, qNo44,
    tStart, tSteps, initial, no44, cost, gain, shapes, located⟩ :=
    p1218_actual_cut_tallies_compose data wf regular S bandT nativeT bandStart bandNo44
      nativeStart nativeNoB nativeNo44
  refine ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, initial, no44, cost, nativeBudget,
    ?_, gain, shapes, located⟩
  calc
    T.fourCount = bandT.fourCount + nativeT.fourCount := cost
    _ ≤ bandT.fourCount + (data.incidence.bondComponentNumber A + _) :=
      Nat.add_le_add_left nativeBudget _
    _ = _ := (Nat.add_assoc _ _ _).symm

end Boltzmann.Molecule.RawIncidence
