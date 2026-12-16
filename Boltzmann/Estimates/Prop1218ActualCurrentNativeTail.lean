module

public import Boltzmann.Molecule.Cutting.Prop1218NativeOriginalGainReplay
public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixOriginalPowers
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedUpperTwoCount
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponentCount

/-!
# Both original gain branches on the same retained current/native state

Use the supplied current V and its literal native materialization throughout.
The two original algorithms provide a tail with the same physical D and
original (12.26). No additional cleanup or change of source is performed.
The original remaining alternative and Reduction 1 remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The current and literal native reductions already retained by the
actual source run the original large/small cases on that same V. -/
theorem q1218_actual_current_native_original_tail
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) (hbond : data.incidence.BondOrientationWellFormed)
    (V : data.incidence.proposition1217UD) (G : ℕ)
    {rho cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (currentReduction : data.incidence.proposition1217ReductionTwo hbond V rho cFive)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ Q : Finset data.incidence.Atom, Q ⊆ V.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ Q →
        data.incidence.PieceIsThirtyThreeA Q A → data.incidence.IsGoodPiece Q A D)
    (rhoNonnegative : 0 ≤ rho)
    (alternative : data.incidence.proposition1217RemainingAlternative D V.lower G cTwo cThree rho)
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let F := generalCutOutputData data wf V.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf V.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf V
    F.incidence.proposition1217ReductionTwo native W rho cFive →
    G ≤ F.incidence.bondComponentNumber W.lower →
    data.incidence.proposition1217Prop1218Conclusion D V cFour rho := by
  intro F native W nativeReduction nativeG
  let M := data.incidence
  by_cases sourceCase : cThree⁻¹ * rho ≤ (F.incidence.bondComponentNumber W.lower : ℝ) ∨
      cTwo⁻¹ * rho ≤ ((F.incidence.proposition1218SourceUpperTwoConnections W).card : ℝ)
  · obtain ⟨_N, _T, _nStart, _tStart, _steps, _four, _noB, _no44, _gain, conclusion⟩ :=
      p1218_native_original_gain_replay data wf regular noTwo V threePower fourPower fivePower
        D reductionOne rhoNonnegative ((le_max_left _ _).trans large) nativeReduction sourceCase
    exact conclusion
  · have lowerSmallNative : (F.incidence.bondComponentNumber W.lower : ℝ) < cThree⁻¹ * rho :=
      lt_of_not_ge (fun h => sourceCase (Or.inl h))
    have lowerSmall : (M.bondComponentNumber V.lower : ℝ) < cThree⁻¹ * rho :=
      lt_of_le_of_lt (Nat.cast_le.mpr (p1218_actual_fixed_lower_component_count_le
        data wf regular hbond V)) lowerSmallNative
    have upperSmallNative : ((F.incidence.proposition1218SourceUpperTwoConnections W).card : ℝ) < cTwo⁻¹ * rho :=
      lt_of_not_ge (fun h => sourceCase (Or.inr h))
    have upperCount := p1218_actual_fixed_sourceUpperTwo_card data wf regular noTwo V
      currentReduction.canonical.1.2.2.2.2
    have upperSmall : ((M.proposition1218SourceUpperTwoConnections V).card : ℝ) ≤ cTwo⁻¹ * rho := by
      exact (Nat.cast_le.mpr upperCount.ge).trans upperSmallNative.le
    have weakSmall : (M.definition1216WeakDegeneracyCount D V.lower : ℝ) < cTwo⁻¹ * rho := by
      rcases alternative with manyG | fewWeak
      · exact False.elim ((not_le_of_gt lowerSmallNative) (manyG.trans (Nat.cast_le.mpr nativeG)))
      · exact fewWeak
    obtain ⟨_stageOne, _stageOneUD, _T, _start, _end, _inside, _canonical,
      _tStart, _prefix, _no44, _goodB, _equation, conclusion⟩ :=
      p1218_stagesOneSix_source_original_powers data wf regular noTwo V threePower fourPower fivePower
        currentReduction upperSmall lowerSmall D weakSmall reductionOne rhoNonnegative
        ((le_max_right _ _).trans large)
    exact conclusion

end Boltzmann.HardSphere
