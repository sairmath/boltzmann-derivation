module

public import Boltzmann.Molecule.Cutting.Prop1215ActualUpDownComposition
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeSourceBudget
public import Boltzmann.Molecule.Cutting.Prop1215ActualFixedDownSourceBudget

/-!
# A physical current UP/DOWN branch with original source charges

Materialize S and execute its actual free-UP / fixed-DOWN split once.
Decode that same complete tally to the original current state. The UP
counter is charged to original components of A; the DOWN counter is
charged through both fixed outputs to original whole full components
contained in S. The two real executions and chronological decoded lists
are retained, with exact additive Four cost and no 33B or 44.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual mixed branch on S constructs one original complete tally
with source costs, even when materialization splits non-full components. -/
theorem q1215_actual_current_up_down_source_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S A)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn (S \ A) (S \ A)) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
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
        (R : data.incidence.proposition1217Tally),
      up.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ upSteps upFin ∧ upFin.remaining = ∅ ∧
      upT.start = Finset.univ ∧ upT.steps = up.incidence.proposition1218UpCutSteps upSteps ∧
      down.incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ downFin t f p ∧ downFin.remaining = ∅ ∧
      downT.start = Finset.univ ∧ downT.fourCount = f ∧
      P.start = Finset.univ ∧ P.remaining = Bᶜ ∧
      P.steps = upT.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image upDecode), sa.2.image upDecode)) ∧
      Q.start = Bᶜ ∧ Q.steps = downT.steps.map (fun sa => (sa.1.image downDecode, sa.2.image downDecode)) ∧
      T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧
      T.fourCount = upT.fourCount + downT.fourCount ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      R.start = S ∧ R.steps = T.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = T.fourCount ∧ R.thirtyThreeBCount = 0 ∧ R.fortyFourCount = 0 ∧
      R.fourCount ≤ data.incidence.bondComponentNumber A +
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
            data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro fixed wfFixed atoms decode B up down upAtoms downAtoms upDecode downDecode
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  have regFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwo Sᶜ false
  obtain ⟨kinds, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have noTop : fixed.incidence.NoCTopFixedEndIn Finset.univ B := by
    intro p member kind side fixedPort
    have originalMember : M.portAtom (ports p).val ∈ A := by
      rw [owner]
      exact (Finset.mem_filter.mp member).2
    have originalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kinds]
      exact kind
    have law := p1218_actual_fixed_cPort_fixed_sdiff_iff data wf S ∅ p
      (Finset.notMem_empty _) originalKind
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at law
    exact sourceNoTop (ports p).val originalMember originalKind
      ((sides p).symm.trans side) (law.mp fixedPort)
  have noBottom : fixed.incidence.NoCBottomFixedEndIn Bᶜ Bᶜ := by
    intro p member kind side fixedPort
    have notInA : M.portAtom (ports p).val ∉ A := by
      rw [owner]
      have outside := Finset.mem_compl.mp member
      simpa only [B, decode, Finset.mem_filter, Finset.mem_univ, true_and] using outside
    have originalMember : M.portAtom (ports p).val ∈ S \ A :=
      Finset.mem_sdiff.mpr ⟨by simpa using (ports p).property, notInA⟩
    have originalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kinds]
      exact kind
    have law := p1218_actual_fixed_cPort_fixed_sdiff_iff data wf S A p notInA originalKind
    have state : (Finset.univ.filter (fun a : fixed.incidence.Atom => (atoms a).val ∉ A)) = Bᶜ := by
      ext a
      simp only [B, decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rw [state] at law
    exact sourceNoBottom (ports p).val originalMember originalKind
      ((sides p).symm.trans side) (law.mp fixedPort)
  obtain ⟨upSteps, upFin, upT, downFin, t, f, p, downT, P, Q, T,
    upRun, upEmpty, upStart, recorded, downRun, downEmpty, downStart, downFour,
    pStart, pEnd, pSteps, qStart, qSteps, tStart, tSteps, cost, noB, no44, _budget, _shapes⟩ :=
    q1215_actual_up_down_original_tally fixed wfFixed regFixed noTwoFixed
      wfFixed.linePathWellFormed.bondOrientation B noTop noBottom
  have upBound := q1215_actual_current_free_up_source_four_bound
    data wf regular S A inside sourceNoTop upSteps upFin upRun
  have upCost : upT.fourCount ≤ M.bondComponentNumber A :=
    (proposition1218_upRun_fourCount_eq recorded).le.trans upBound
  have downBound := q1215_actual_fixed_down_source_four_bound fixed wfFixed regFixed Bᶜ noBottom
    downFin t f p downRun
  have downAll : f ≤ (Finset.univ.filter (fun c : fixed.incidence.BondComponent Finset.univ =>
      ∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c,
        fixed.incidence.degreeIn Finset.univ a = 4)).card := by
    apply downBound.trans
    apply Finset.card_le_card
    intro c member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2.1⟩
  have downCost := downFour.le.trans
    (downAll.trans (p1218_actual_fixed_full_components_card_le data wf regular S))
  obtain ⟨R, rStart, rSteps, rFour, rNoB, rNo44, rShapes⟩ :=
    p1218_actual_fixed_tally_original_tally data wf regular S T tStart noB no44
  refine ⟨upSteps, upFin, upT, downFin, t, f, p, downT, P, Q, T, R,
    upRun, upEmpty, upStart, recorded, downRun, downEmpty, downStart, downFour,
    pStart, pEnd, pSteps, qStart, qSteps, tStart, tSteps, cost, noB, no44,
    rStart, rSteps, rFour, rNoB, rNo44, ?_, rShapes⟩
  exact (rFour.trans cost).le.trans (Nat.add_le_add upCost downCost)

end Boltzmann.Molecule.RawIncidence
