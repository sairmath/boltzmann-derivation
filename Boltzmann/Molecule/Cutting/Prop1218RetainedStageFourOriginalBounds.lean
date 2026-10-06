module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourOriginalRawDichotomy
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedGoodCount
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLayerFull
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedNoUpperTwo
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedWeakSeedReplay
public import Boltzmann.Molecule.Cutting.Prop1218WholeFullLayerBudget

/-!
# Original terminal bounds on the actual retained source and original D

Construct the whole native partition of a retained source, derive all its
geometric and numerical Stage 4 inputs, execute Stage 4 and one terminal
branch, and replay that exact tally to the original retained state. The
source weak-seed exclusion and Reduction 1 prove goodness under the same
original D. Every preprocessing Four is charged to the source layers.
The small branch has the original five/one and rho/35 bounds from this
same execution, without a native splitting datum or extra source budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual retained source constructs a complete original-D tally and
both numerical alternatives, with the exact native mapped list retained. -/
theorem p1218_retained_stageFour_original_bounds
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (none : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (seedState L : Finset data.incidence.Atom) (later : U.state ⊆ seedState)
    (outside : U.lower ⊆ L \ data.incidence.proposition1218StageThreeWeakSeeds seedState D L)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ B : Finset data.incidence.Atom, B ⊆ S → data.incidence.PieceIsThirtyThreeA S B →
        data.incidence.IsGoodPiece S B D)
    {rho3 cThree cFive : ℝ}
    (rhoNonnegative : 0 ≤ rho3)
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (initialLower : (Nat.card {c : data.incidence.BondComponent U.lower //
      data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} : ℝ) ≤ cThree⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    ∃ (nativeT : fixed.incidence.proposition1217Tally) (T : data.incidence.proposition1217Tally)
      (last : MoleculeData) (V : last.incidence.proposition1217UD),
      nativeT.start = Finset.univ ∧ T.start = U.state ∧
      T.steps = nativeT.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      T.fourCount = nativeT.fourCount ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        sa.2 ⊆ U.lower ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      rho3 / 6 - 20 * cFive⁻¹ * rho3 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ∧
      rho3 / 7 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ∧
      (last.incidence.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      ((upsilon d ^ 2 / 1000000 * rho3 ≤
          (last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V) : ℝ) ∧
        upsilon d ^ 2 / 10000000 * rho3 ≤ (T.goodCount D : ℝ) ∧
        (T.fourCount : ℝ) ≤ (3 * cThree⁻¹ + 20 * cFive⁻¹) * rho3) ∨
      ((last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V) : ℝ) ≤
          upsilon d ^ 2 / 1000000 * rho3 ∧
        (last.incidence.proposition1218GoodUDConnections V).card ≤ 5 * T.goodCount D +
          (last.incidence.proposition1217FullComponentNumber V +
            last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V)) ∧
        rho3 / 35 ≤ (T.goodCount D : ℝ) ∧
        (T.fourCount : ℝ) ≤ (2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho3)) := by
  intro fixed atoms decode
  let wfFixed := generalCutOutputData_wellFormed data wf U.stateᶜ false
  let native := wfFixed.linePathWellFormed.bondOrientation
  let W := p1218_actual_fixed_partition data wf U
  have regFixed := generalCutOutputData_isRegular data wf U.stateᶜ regular false
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwo U.stateᶜ false
  obtain ⟨udFixed, noTopFixed⟩ := p1218_actual_fixed_partition_isUD data wf regular U ud noTop
  have properFixed := p1218_actual_fixed_lower_proper data wf regular hbond U proper
  have noneFixed := p1218_actual_fixed_no_upperTwo data wf regular noTwo U ud noTop none
  have degree : ∀ a ∈ U.lower, 3 ≤ data.incidence.degreeIn U.state a := by
    intro a member
    have values := proper.2.1 a member
    omega
  have goodFixed : rho3 / 6 ≤ ((fixed.incidence.proposition1218GoodUDConnections W).card : ℝ) := by
    rw [p1218_actual_fixed_goodUD_card data wf regular hbond U degree]
    exact initialGood
  have fullFixed : (fixed.incidence.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3 :=
    (Nat.cast_le.mpr (p1218_actual_fixed_full_upper_le data wf regular hbond U)).trans initialFull
  have lowerFixed : (Nat.card {c : fixed.incidence.BondComponent W.lower //
      fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho3 :=
    (Nat.cast_le.mpr (p1218_actual_fixed_full_layer_count_le data wf regular hbond U.state U.lower
      (proposition1217_lower_subset_state U))).trans initialLower
  obtain ⟨middle, wfMiddle, V, middleWhole, tallies, n, _trace,
    cleanup, terminal, nativeT, _cleanupStart, _cleanupNoB, _cleanupNo44, preCost,
    _terminalStart, _terminalNo44, _terminalLower, nativeStart, nativeNo44, nativeLower, nativeCost,
    _pairGain, exactCrossings, crossings, full, branch⟩ :=
    p1218_stageFour_original_raw_input_dichotomy fixed wfFixed regFixed noTwoFixed native W rfl
      udFixed noTopFixed properFixed noneFixed d rhoNonnegative goodFixed fullFixed lowerFixed constants
  let A := p1218_stageFour_detached_lower_carrier middle.incidence V.lower
  let free := generalCutOutputData middle wfMiddle Aᶜ true
  let final := p1218_stageFour_free_partition middle wfMiddle V middleWhole A
  obtain ⟨T, tStart, steps, four, no44, gain, goodB, _allGood⟩ :=
    p1218_actual_fixed_tally_good_after_weakSeeds data wf regular noTwo U D seedState L later outside
      reductionOne nativeT nativeStart nativeNo44 nativeLower
  let pre := (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount
  have wholeCost : ((Finset.univ.filter (fun c : fixed.incidence.BondComponent Finset.univ =>
      ∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c, fixed.incidence.degreeIn Finset.univ a = 4)).card : ℝ) ≤
      (fixed.incidence.proposition1217FullComponentNumber W : ℝ) +
        (Nat.card {c : fixed.incidence.BondComponent W.lower //
          fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) := by
    exact_mod_cast p1218_whole_full_components_le_layers fixed.incidence W rfl
  have preReal : (pre : ℝ) ≤ (2 * cThree⁻¹ + 10 * cFive⁻¹) * rho3 := by
    have supplied : (pre : ℝ) ≤
        ((Finset.univ.filter (fun c : fixed.incidence.BondComponent Finset.univ =>
          ∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c, fixed.incidence.degreeIn Finset.univ a = 4)).card : ℝ) +
          (Nat.card {c : fixed.incidence.BondComponent W.lower //
            fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) := by
      exact_mod_cast preCost
    nlinarith
  have cost : T.fourCount = pre + terminal.fourCount := four.trans nativeCost
  have costReal : (T.fourCount : ℝ) = (pre : ℝ) + (terminal.fourCount : ℝ) := by exact_mod_cast cost
  refine ⟨nativeT, T, free, final, nativeStart, tStart, steps, four, no44, goodB, exactCrossings, crossings, full, ?_⟩
  rcases branch with ⟨large, pairGain, terminalCost⟩ | ⟨small, pairGain, pairCount, terminalCost⟩
  · exact Or.inl ⟨large, pairGain.trans (Nat.cast_le.mpr gain), by nlinarith⟩
  · exact Or.inr ⟨small, pairGain.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 gain) _),
      pairCount.trans (Nat.cast_le.mpr gain), by nlinarith⟩

end Boltzmann.Molecule.RawIncidence
