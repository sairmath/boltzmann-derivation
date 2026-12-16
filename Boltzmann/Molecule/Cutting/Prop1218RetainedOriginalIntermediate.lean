module

public import Boltzmann.Molecule.Cutting.Prop1218OriginalPowerConstants
public import Boltzmann.Molecule.Cutting.Prop1218RetainedStageFourOriginalBounds

/-!
# The intermediate comparison in original equation (13.23)

Keep the original hundredth-power choices before replacing them by the
weaker scalar budget used by the existing Stage 6 counting producer.
The same original source estimates imply the intermediate comparison.
The threshold 840 is already part of the original power-constant entry;
no constant, molecule, cutting sequence or final count is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The original Stage 6 source budgets and original power choices give
the middle-to-last inequality in (13.23), independently of its good tally. -/
theorem p1218_stageSix_original_intermediate_of_powers
    (d : ℕ) {cThree rho K H X : ℝ}
    (baseLarge : 840 ≤ cThree) (rhoNonnegative : 0 ≤ rho)
    (crossings : rho / 6 - 20 * ((cThree ^ 100) ^ 100)⁻¹ * rho ≤ K)
    (full : H ≤ 10 * ((cThree ^ 100) ^ 100)⁻¹ * rho)
    (small : X ≤ upsilon d ^ 2 / 1000000 * rho) :
    rho / 35 ≤ (K - (H + X)) / 5 := by
  have baseOne : 1 ≤ cThree := le_trans (by norm_num) baseLarge
  have squareLarge : (2000 : ℝ) ≤ cThree ^ 2 := by nlinarith only [baseLarge]
  have squareFour : cThree ^ 2 ≤ cThree ^ 100 :=
    pow_le_pow_right₀ baseOne (by norm_num)
  have baseFour : cThree ≤ cThree ^ 100 := le_self_pow₀ baseOne (by norm_num)
  have fourFive : cThree ^ 100 ≤ (cThree ^ 100) ^ 100 :=
    le_self_pow₀ (baseOne.trans baseFour) (by norm_num)
  have fiveLarge : (2000 : ℝ) ≤ (cThree ^ 100) ^ 100 :=
    squareLarge.trans (squareFour.trans fourFive)
  have inverse : ((cThree ^ 100) ^ 100)⁻¹ ≤ (2000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) fiveLarge
  have weighted := mul_le_mul_of_nonneg_right inverse rhoNonnegative
  norm_num at weighted
  have upsilonPositive := upsilon_pos d
  have upsilonSmall := upsilon_lt_one d
  have upsilonSquare : upsilon d ^ 2 ≤ 1 := by
    nlinarith only [upsilonPositive, upsilonSmall]
  have scaled := mul_le_mul_of_nonneg_right upsilonSquare rhoNonnegative
  nlinarith only [crossings, full, small, weighted, scaled, rhoNonnegative]


open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original power choices add the complete (13.23) chain on the same
actual retained-source execution, terminal molecule and original splitting datum.
Both alternatives and all previous source, tally and cost fields are retained. -/
theorem p1218_retained_stageFour_original_powers_chain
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
    {rho3 cThree : ℝ}
    (rhoNonnegative : 0 ≤ rho3)
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * ((cThree ^ 100) ^ 100)⁻¹ * rho3)
    (initialLower : (Nat.card {c : data.incidence.BondComponent U.lower //
      data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} : ℝ) ≤ cThree⁻¹ * rho3)
    (large : max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * ((upsilon d) ^ 2 / 10000000))) ≤ cThree) :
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
      rho3 / 6 - 20 * ((cThree ^ 100) ^ 100)⁻¹ * rho3 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ∧
      rho3 / 7 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ∧
      (last.incidence.proposition1217FullComponentNumber V : ℝ) ≤ 10 * ((cThree ^ 100) ^ 100)⁻¹ * rho3 ∧
      ((upsilon d ^ 2 / 1000000 * rho3 ≤
          (last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V) : ℝ) ∧
        upsilon d ^ 2 / 10000000 * rho3 ≤ (T.goodCount D : ℝ) ∧
        (T.fourCount : ℝ) ≤ (3 * cThree⁻¹ + 20 * ((cThree ^ 100) ^ 100)⁻¹) * rho3) ∨
      ((last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V) : ℝ) ≤
          upsilon d ^ 2 / 1000000 * rho3 ∧
        (last.incidence.proposition1218GoodUDConnections V).card ≤ 5 * T.goodCount D +
          (last.incidence.proposition1217FullComponentNumber V +
            last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V)) ∧
        rho3 / 35 ≤ (T.goodCount D : ℝ) ∧
        (rho3 / 35 ≤ (((last.incidence.proposition1218GoodUDConnections V).card : ℝ) -
          ((last.incidence.proposition1217FullComponentNumber V : ℝ) +
            (last.incidence.proposition1218OvComponentNumber V.state
              (last.incidence.proposition1218MainudX1 V) : ℝ))) / 5 ∧
          (((last.incidence.proposition1218GoodUDConnections V).card : ℝ) -
          ((last.incidence.proposition1217FullComponentNumber V : ℝ) +
            (last.incidence.proposition1218OvComponentNumber V.state
              (last.incidence.proposition1218MainudX1 V) : ℝ))) / 5 ≤ (T.goodCount D : ℝ)) ∧
        (T.fourCount : ℝ) ≤ (2 * cThree⁻¹ + 20 * ((cThree ^ 100) ^ 100)⁻¹ + upsilon d ^ 2 / 1000000) * rho3)) := by
  intro fixed atoms decode
  have constants := p1218_stageFour_rho_constants_of_original_powers d rhoNonnegative large
  obtain ⟨nativeT, T, last, V, nativeStart, tStart, steps, four, no44,
    goodB, exactCrossings, crossings, full, branch⟩ :=
    p1218_retained_stageFour_original_bounds data wf regular noTwo hbond U ud noTop
      proper none D seedState L later outside reductionOne rhoNonnegative initialGood
      initialFull initialLower constants
  refine ⟨nativeT, T, last, V, nativeStart, tStart, steps, four, no44,
    goodB, exactCrossings, crossings, full, ?_⟩
  rcases branch with largeBranch | ⟨small, fiveOne, good, cost⟩
  · exact Or.inl largeBranch
  · have middle := p1218_stageSix_original_intermediate_of_powers d
      ((le_max_left _ _).trans large) rhoNonnegative exactCrossings full small
    have fiveOneReal : ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ≤
        5 * (T.goodCount D : ℝ) +
          ((last.incidence.proposition1217FullComponentNumber V : ℝ) +
            (last.incidence.proposition1218OvComponentNumber V.state
              (last.incidence.proposition1218MainudX1 V) : ℝ)) := by
      exact_mod_cast fiveOne
    exact Or.inr ⟨small, fiveOne, good, ⟨middle, by linarith only [fiveOneReal]⟩, cost⟩

end Boltzmann.Molecule.RawIncidence
