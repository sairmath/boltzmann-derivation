module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeAfterStageOne

/-!
# One original Stage 1 prefix followed by actual SELECT and upper cleanup

Call Stage 1 once and run the actual SELECT-family producer on that same
retained source. Append its native-derived original run and upper cleanup
to the original prefix. Keep exact costs, native execution witnesses,
retained geometry and original-D goodness after removal of current weak
seeds. Small-branch numerical facts are conclusions under the original
weak-count and the produced state's restricted-Z0 tests.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Stages 1 and 3 construct one original chronological prefix and its
actual retained geometry. Stage 2's small test is on the produced V. -/
theorem p1218_stagesOneThree_actual_source
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let M := data.incidence
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
      let F := generalCutOutputData data wf V.stateᶜ false
      let wfF := generalCutOutputData_wellFormed data wf V.stateᶜ false
      let atomsF := generalCutOutputAtomEquiv data wf V.stateᶜ false
      let selected := fun A : Finset M.Atom =>
        Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
      let G := fun A => generalCutOutputData F wfF (selected A) true
      let decode := fun (A : Finset M.Atom) (a : (G A).incidence.Atom) =>
        (atomsF ((generalCutOutputAtomEquiv F wfF (selected A) true) a).val).val
      ∃ (family : Finset (Finset M.Atom)) (n : ℕ) (cuts : List M.Atom)
          (Q K P : M.proposition1217Run) (f : Finset M.Atom → ℕ)
          (parts : Finset M.Atom → M.proposition1217Run),
        M.proposition1218StageThreeSelectOutput V Y family n ∧
        let W := (V.afterFreeCut (family.biUnion id)).afterFreeCut cuts.toFinset
        P.start = U.state ∧ P.remaining = W.state ∧
        P.steps = R.steps ++ (Q.steps ++ K.steps) ∧
        P.fourCount = R.fourCount + family.sum f ∧ P.fourCount ≤ R.fourCount + Y.card ∧
        (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        W.state ⊆ V.state ∧ W.upper = V.upper ∩ W.state ∧ W.lower = V.lower ∩ W.state ∧
        W.lower ⊆ V.lower \ Y ∧
        M.proposition1217IsUDMolecule hbond W ∧
        M.NoCTopFixedEndIn W.state W.upper ∧
        M.proposition1218StageThreeOvProper hbond W.state W.lower ∧
        M.proposition1218SourceUpperTwoConnections W = ∅ ∧
        (M.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
        Nat.card {c : M.BondComponent W.lower // M.r106IsFullIn W.state (M.componentOfClass W.lower c)} ≤
          M.bondComponentNumber U.lower ∧
        (∀ S ⊆ W.state, ∀ B ⊆ W.lower, M.PieceIsThirtyThreeB S B → M.IsGoodPiece S B D) ∧
        ((M.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3 →
          (M.proposition1218OvComponentNumber V.state (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤
            (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 →
          proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤ rho3 / 30 →
          (P.fourCount : ℝ) ≤ 3 * cTwo⁻¹ * rho3 ∧
            rho3 / 6 ≤ ((M.proposition1218GoodUDConnections W).card : ℝ)) ∧
      ∀ A ∈ family,
        (parts A).start = V.state ∧ (parts A).remaining = V.state \ A ∧
        (parts A).fourCount = f A ∧
        (∀ sa ∈ (parts A).steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        f A ≤ 1 ∧ (0 < f A → ∀ a ∈ A, M.degreeIn V.state a = 4) ∧
        ∃ (fin : DownState (G A).incidence) (t p : ℕ)
          (tally : (G A).incidence.proposition1217Tally),
          (G A).incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t (f A) p ∧ fin.remaining = ∅ ∧
          tally.start = Finset.univ ∧ tally.fourCount = f A ∧
          tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
          (parts A).steps = tally.steps.map
            (fun sa => (V.state \ (A \ sa.1.image (decode A)), sa.2.image (decode A))) := by
  classical
  intro M
  obtain ⟨R, V, rStart, rEnd, vInside, vUpper, vLower, canonical, none, rFour,
    full, good, singletons, _⟩ := proposition1218_stageOne_exists_source_bound
      wf.linePathWellFormed wf.parentAcyclic regular wf.atomsHaveTwoTopPorts
      wf.atomsHaveTwoBottomPorts noTwo U red small constants
  have continuation := p1218_stageThree_actual_source_after_stageOne data wf regular noTwo U R V
    rStart rEnd vInside vLower canonical none rFour full good singletons D
  exact ⟨R, V, rStart, rEnd, vInside, vUpper, vLower, canonical, none, rFour, continuation⟩

end Boltzmann.Molecule.RawIncidence
