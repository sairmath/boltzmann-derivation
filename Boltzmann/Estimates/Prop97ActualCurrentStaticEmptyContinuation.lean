module

public import Boltzmann.Estimates.Prop97ActualEmptyContextStaticGain
public import Boltzmann.Estimates.Prop1218ActualCurrentNativeEntry

/-!
# Continue the same genuine current source on an empty physical context

The actual selected-half cleanup supplies a current Reduction Two and its
strong lower alternative. Materialize that same retained partition through
the literal fixed cut, execute the D-free static whole-source algorithm once,
then replay its exact cuts on the original carrier. Four and the raw all-33
count are unchanged. The derived real-port empty-context reader gives the
actual analytic good count, with no physical point or weak-success premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Consume the genuine same-V cleanup source; its current Reduction Two
and strong geometric alternative are the actual upstream source packet.
The returned continuation is selected before all empty contexts. -/
theorem q97_actual_current_static_empty_continuation
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (V : data.incidence.proposition1217UD)
    (rho d : ℕ) (cTwo : ℝ) :
    let cThree := cTwo ^ (100 : ℕ)
    let cFour := cThree ^ (100 : ℕ)
    let cFive := cFour ^ (100 : ℕ)
    data.incidence.proposition1217ReductionTwo hbond V (rho : ℝ) cFive →
    (∀ K ∈ data.incidence.proposition1218StageTwoLowerComponents V.state V.lower,
      2 ≤ (data.incidence.udIntactBondsBetween hbond V.state K V.upper).card ∨
        (data.incidence.udIntactBondsBetween hbond V.state K V.upper).card = 1 ∧
          ∃ n ∈ K, data.incidence.degreeIn V.state n = 3) →
    max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo →
    ∃ T : data.incidence.proposition1217Tally,
      T.start = V.state ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      cFour⁻¹ * (rho : ℝ) ≤ upsilon d / 2 *
        (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) : ℝ) -
          (d : ℝ) * T.fourCount ∧
      (∀ ctx : GoodnessContext d data.incidence, ctx.restriction = ∅ →
        cFour⁻¹ * (rho : ℝ) ≤ proposition1217Gain d
          (ctx.goodCount (q1217TallyComponents T)) T.fourCount) ∧
      ∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts data.incidence W (T.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts data.incidence W (T.steps.map Prod.snd) 0
        let state : OperationTree.State data.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf data.incidence V.state), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents T, restriction⟩ := by
  intro cThree cFour cFive reduction strong large
  let F := generalCutOutputData data wf V.stateᶜ false
  let wfF := generalCutOutputData_wellFormed data wf V.stateᶜ false
  let U := p1218_actual_fixed_partition data wf V
  have regularF := generalCutOutputData_isRegular data wf V.stateᶜ regular false
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo V.stateᶜ false
  obtain ⟨nativeReduction, _lowerCount⟩ := q1218_actual_current_native_entry
    data wf regular hbond V reduction strong
  obtain ⟨nativeT, nativeStart, nativeNo44, rawGain⟩ :=
    q97_actual_static_complete_raw_gain F wfF regularF noTwoF U rfl rho d cTwo nativeReduction large
  obtain ⟨T, start, _steps, four, no44, rawCount, shapes, _nativeB⟩ :=
    p1218_actual_fixed_tally_original_general data wf regular V.state nativeT nativeStart nativeNo44
  have sameRaw :
      T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) =
        nativeT.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) := rawCount
  have paid : cFour⁻¹ * (rho : ℝ) ≤ upsilon d / 2 *
      (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) : ℝ) -
        (d : ℝ) * T.fourCount := by
    rw [sameRaw, four]
    exact rawGain
  refine ⟨T, start, no44, shapes, paid, ?_, ?_⟩
  · intro ctx blank
    have credit := q97_actual_empty_context_tally_thirtyThree_credit data wf regular noTwo T ctx blank
    have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr credit)
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    exact paid.trans (sub_le_sub_right weighted _)
  · intro W restriction
    simpa only [start] using q1217_actual_tally_operation W T restriction

end
end Boltzmann.HardSphere
