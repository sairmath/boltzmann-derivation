module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualIsolatedStep
public import Boltzmann.Molecule.Cutting.Prop1218StageFourUpperPotential

/-!
# Actual Stage 4 execution with isolated and unique-boundary rules

Every operation records its actual native tally and recurses on the exact
standalone free output. Atom-cardinality induction stops both rules on the
same final carrier. Its Four budget, GoodUD loss and upper-component budget
are derived for this one generated execution and its native tally list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The two actual Stage 4 subset-removal rules, with native complete tallies
and the exact changing free carrier. Only unique UD-boundary cuts increment
its counter; no terminal or numerical conclusion is stored as trace input. -/
inductive proposition1218StageFourActualTrace :
    (data : MoleculeData) → data.incidence.proposition1217UD →
    List (Σ output : MoleculeData, output.incidence.proposition1217Tally) →
    (last : MoleculeData) → last.incidence.proposition1217UD → ℕ → Prop
  | nil (data : MoleculeData) (U : data.incidence.proposition1217UD) :
      proposition1218StageFourActualTrace data U [] data U 0
  | fixed (data : MoleculeData) (wf : data.WellFormed)
      (hbond : data.incidence.BondOrientationWellFormed)
      (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
      (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
      (full : data.incidence.r106IsFullIn Finset.univ A) (e : data.incidence.BondEdge)
      (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
      (tally : (generalCutOutputData data wf Aᶜ false).incidence.proposition1217Tally)
      (start : tally.start = Finset.univ)
      {tail : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)}
      {last : MoleculeData} {V : last.incidence.proposition1217UD} {n : ℕ}
      (rest : proposition1218StageFourActualTrace (generalCutOutputData data wf Aᶜ true)
        (p1218_stageFour_free_partition data wf U whole A) tail last V n) :
      proposition1218StageFourActualTrace data U
        (⟨generalCutOutputData data wf Aᶜ false, tally⟩ :: tail) last V
        (n + if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0)

  | isolated (data : MoleculeData) (wf : data.WellFormed)
      (hbond : data.incidence.BondOrientationWellFormed)
      (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
      (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper) (nonempty : A.Nonempty)
      (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
      (tally : (generalCutOutputData data wf Aᶜ false).incidence.proposition1217Tally)
      (start : tally.start = Finset.univ)
      {tail : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)}
      {last : MoleculeData} {V : last.incidence.proposition1217UD} {n : ℕ}
      (rest : proposition1218StageFourActualTrace (generalCutOutputData data wf Aᶜ true)
        (p1218_stageFour_free_partition data wf U whole A) tail last V n) :
      proposition1218StageFourActualTrace data U
        (⟨generalCutOutputData data wf Aᶜ false, tally⟩ :: tail) last V n

/-- Source-generated execution of both Stage 4 subset rules, with the same
terminal carrier, native tally list, both terminal exclusions and both initial
component budgets. Phase-dependent conditions are separate from this result. -/
theorem p1218_stageFour_actual_iteration
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower) :
    ∃ (last : MoleculeData) (wfLast : last.WellFormed) (V : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)) (n : ℕ),
      proposition1218StageFourActualTrace data U tallies last V n ∧
      V.state = Finset.univ ∧ last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      last.incidence.proposition1217IsUDMolecule wfLast.linePathWellFormed.bondOrientation V ∧
      last.incidence.NoCTopFixedEndIn V.state V.upper ∧
      last.incidence.proposition1218StageThreeOvProper wfLast.linePathWellFormed.bondOrientation V.state V.lower ∧
      (∀ A ⊆ V.upper, last.incidence.r106IsFullIn Finset.univ A → ∀ e : last.incidence.BondEdge,
        last.incidence.udIntactBondsBetween wfLast.linePathWellFormed.bondOrientation Finset.univ A (Finset.univ \ A) ≠ {e}) ∧
      (∀ A ⊆ V.upper, A.Nonempty →
        last.incidence.udIntactBondsBetween wfLast.linePathWellFormed.bondOrientation Finset.univ A (Finset.univ \ A) ≠ ∅) ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧ entry.2.thirtyThreeBCount = 0 ∧ entry.2.fortyFourCount = 0) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum +
        (Finset.univ.filter (fun c : last.incidence.BondComponent Finset.univ =>
          ∀ a ∈ last.incidence.toyBondComponentAtoms Finset.univ c, last.incidence.degreeIn Finset.univ a = 4)).card ≤
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card ∧
      (data.incidence.proposition1218GoodUDConnections U).card ≤
        (last.incidence.proposition1218GoodUDConnections V).card + 2 * n ∧
      n + Fintype.card (last.incidence.BondComponent V.upper) ≤
        Fintype.card (data.incidence.BondComponent U.upper) ∧
      (data.incidence.proposition1218GoodUDConnections U).card ≤
        (last.incidence.proposition1218GoodUDConnections V).card +
          2 * Fintype.card (data.incidence.BondComponent U.upper) := by
  classical
  induction fuel : Fintype.card data.incidence.Atom using Nat.strong_induction_on generalizing data with
  | h bound ih =>
    by_cases isolated : ∃ A : Finset data.incidence.Atom,
        A ⊆ U.upper ∧ A.Nonempty ∧
          data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅
    · obtain ⟨A, inside, nonempty, boundary⟩ := isolated
      let free := generalCutOutputData data wf Aᶜ true
      let wfFree := generalCutOutputData_wellFormed data wf Aᶜ true
      let native := wfFree.linePathWellFormed.bondOrientation
      let W := p1218_stageFour_free_partition data wf U whole A
      obtain ⟨regFree, noTwoFree, udFree, noTopFree, properFree, shrink, loss,
          tally, start, no33B, no44, potential⟩ :=
        p1218_stageFour_actual_isolated_step data wf regular noTwo hbond U whole ud noTop proper A inside nonempty boundary
      have smaller : Fintype.card free.incidence.Atom < bound := shrink.trans_eq fuel
      obtain ⟨last, wfLast, V, tail, n, trace, vWhole, regLast, noTwoLast, udLast, noTopLast,
          properLast, terminal, noIsolated, talliesValid, fourBudget, goodBudget, upperBudget, _⟩ :=
        ih (Fintype.card free.incidence.Atom) smaller free wfFree regFree noTwoFree native W rfl udFree noTopFree properFree rfl
      dsimp only [free, W] at fourBudget goodBudget upperBudget
      have oneUpper := p1218_stageFour_isolated_upper_component_potential data wf hbond U whole A boundary
      have totalUpper : n + Fintype.card (last.incidence.BondComponent V.upper) ≤
          Fintype.card (data.incidence.BondComponent U.upper) := by omega
      have totalGood : (data.incidence.proposition1218GoodUDConnections U).card ≤
          (last.incidence.proposition1218GoodUDConnections V).card + 2 * n := loss.trans goodBudget
      refine ⟨last, wfLast, V, ⟨generalCutOutputData data wf Aᶜ false, tally⟩ :: tail, n,
        .isolated data wf hbond U whole A inside nonempty boundary tally start trace,
        vWhole, regLast, noTwoLast, udLast, noTopLast, properLast, terminal, noIsolated,
        ?_, ?_, totalGood, totalUpper, ?_⟩
      · intro entry member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨start, no33B, no44⟩
        · exact talliesValid entry member
      · simp only [List.map_cons, List.sum_cons]
        omega
      · omega
    · by_cases more : ∃ A : Finset data.incidence.Atom,
          A ⊆ U.upper ∧ data.incidence.r106IsFullIn Finset.univ A ∧
          ∃ e : data.incidence.BondEdge,
            data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}
      · obtain ⟨A, inside, full, e, boundary⟩ := more
        let free := generalCutOutputData data wf Aᶜ true
        let wfFree := generalCutOutputData_wellFormed data wf Aᶜ true
        let native := wfFree.linePathWellFormed.bondOrientation
        let W := p1218_stageFour_free_partition data wf U whole A
        obtain ⟨regFree, noTwoFree, udFree, noTopFree, properFree, shrink, loss,
            tally, start, no33B, no44, potential⟩ :=
          p1218_stageFour_actual_fixed_step data wf regular noTwo hbond U whole ud noTop proper A inside full boundary
        have smaller : Fintype.card free.incidence.Atom < bound := shrink.trans_eq fuel
        obtain ⟨last, wfLast, V, tail, n, trace, vWhole, regLast, noTwoLast, udLast, noTopLast,
            properLast, terminal, noIsolated, talliesValid, fourBudget, goodBudget, upperBudget, _⟩ :=
          ih (Fintype.card free.incidence.Atom) smaller free wfFree regFree noTwoFree native W rfl udFree noTopFree properFree rfl
        dsimp only [free, W] at fourBudget goodBudget upperBudget
        have oneUpper := p1218_stageFour_free_upper_component_potential data wf hbond U whole A inside boundary
        have totalUpper : (n + if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0) +
            Fintype.card (last.incidence.BondComponent V.upper) ≤
            Fintype.card (data.incidence.BondComponent U.upper) := by omega
        have totalGood : (data.incidence.proposition1218GoodUDConnections U).card ≤
            (last.incidence.proposition1218GoodUDConnections V).card +
              2 * (n + if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0) := by
          by_cases boundaryUD : data.incidence.proposition1217IsUDConnection U e.val
          · rw [ite_eq_left boundaryUD] at loss ⊢
            omega
          · rw [ite_eq_right boundaryUD] at loss ⊢
            omega
        refine ⟨last, wfLast, V, ⟨generalCutOutputData data wf Aᶜ false, tally⟩ :: tail,
          n + if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0,
          .fixed data wf hbond U whole A inside full e boundary tally start trace,
          vWhole, regLast, noTwoLast, udLast, noTopLast, properLast, terminal, noIsolated,
          ?_, ?_, totalGood, totalUpper, ?_⟩
        · intro entry member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨start, no33B, no44⟩
          · exact talliesValid entry member
        · simp only [List.map_cons, List.sum_cons]
          omega
        · omega
      · refine ⟨data, wf, U, [], 0, .nil data U, whole, regular, noTwo, ud, noTop, proper,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro A inside full e boundary
          exact more ⟨A, inside, full, e, boundary⟩
        · intro A inside nonempty boundary
          exact isolated ⟨A, inside, nonempty, boundary⟩
        · intro entry member
          cases member
        · simp only [List.map_nil, List.sum_nil, Nat.zero_add, le_refl]
        · simp only [Nat.mul_zero, Nat.add_zero, le_refl]
        · simp only [Nat.zero_add, le_refl]
        · exact Nat.le_add_right _ _

end Boltzmann.Molecule.RawIncidence
