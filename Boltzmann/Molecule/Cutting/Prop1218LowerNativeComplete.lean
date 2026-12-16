module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeFinish
public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeBudget

/-!
# Original source budget and physical data for the actual complete free MD

Invoke the native physical lower producer once and retain its exact tally.
The literal component injection pays every actual Four from the original
lower full-component number at U.state. The same prescribed physical D
proves goodness of every actual 33B; the actual 44 count is zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Stage 5's actual free lower output is completely cut by the original
algorithm with its actual physical D, trace, Four budget and good 33B.
The source UD properness and weak count generate all native prerequisites,
and the actual native component injection charges Four to original MD. -/
theorem p1218_lower_actual_free_finish_original_budget
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0) :
    let free := generalCutOutputData data wf U.lower true
    let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
    let freeD := p1218_actual_output_splittingData data wf U.lower true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      free.incidence.proposition1218LowerFinishTrace native Finset.univ T.steps ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount ≤ (free.incidence.p1218_fullLowerComponents Finset.univ Finset.univ).card ∧
      T.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
        data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} ∧
      T.fourCount ≤ Nat.card {c : free.incidence.BondComponent Finset.univ //
        free.incidence.r106IsFullIn Finset.univ (free.incidence.componentOfClass Finset.univ c)} ∧
      (∀ sa ∈ T.steps, ∀ q ∈ sa.1, free.incidence.degreeIn sa.1 q = 3 ∨ free.incidence.degreeIn sa.1 q = 4) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → free.incidence.IsGoodPiece sa.1 sa.2 freeD) ∧
      T.thirtyThreeBCount ≤ T.goodCount freeD ∧ T.fortyFourCount = 0 := by
  intro free native freeD
  obtain ⟨T, start, trace, shapes, actualBudget, nativeBudget, degrees, good, count, no44⟩ :=
    p1218_lower_actual_free_finish data wf regular noTwo hbond U whole noReverse proper D noWeak
  exact ⟨T, start, trace, shapes, actualBudget,
    nativeBudget.trans (p1218_lower_actual_free_full_budget data wf hbond U whole noReverse),
    nativeBudget, degrees, good, count, no44⟩

end Boltzmann.Molecule.RawIncidence
