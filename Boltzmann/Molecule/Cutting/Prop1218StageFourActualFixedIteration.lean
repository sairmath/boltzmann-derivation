module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedStep

/-!
# Terminating actual-carrier iteration of Stage 4 unique-boundary fixed cuts

The execution relation records each source subset and boundary bond, its
actual fixed-output elementary tally, and the exact actual free output as
the input to the next operation. Atom-cardinality induction constructs a
terminal execution. Full-component potential telescopes along its same
tallies, and the GoodUD loss is charged to its actual UD-boundary steps.

This handles the unique-boundary fixed-cut rule, not the isolated-subset
rule or phase-dependent weak degeneracy. It does not yet bound the number
of UD-boundary steps by the initial upper-component budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- An actual sequence of unique-boundary fixed cuts. The output list
contains the existing complete native tallies on their actual molecule
carriers. The counter records exactly the cuts whose boundary is a UD
connection in the current state. -/
inductive proposition1218StageFourActualFixedTrace :
    (data : MoleculeData) → data.incidence.proposition1217UD →
    List (Σ output : MoleculeData, output.incidence.proposition1217Tally) →
    (last : MoleculeData) → last.incidence.proposition1217UD → ℕ → Prop
  | nil (data : MoleculeData) (U : data.incidence.proposition1217UD) :
      proposition1218StageFourActualFixedTrace data U [] data U 0
  | cons (data : MoleculeData) (wf : data.WellFormed)
      (hbond : data.incidence.BondOrientationWellFormed)
      (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
      (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
      (full : data.incidence.r106IsFullIn Finset.univ A) (e : data.incidence.BondEdge)
      (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
      (tally : (generalCutOutputData data wf Aᶜ false).incidence.proposition1217Tally)
      (start : tally.start = Finset.univ)
      {tail : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)}
      {last : MoleculeData} {V : last.incidence.proposition1217UD} {n : ℕ}
      (rest : proposition1218StageFourActualFixedTrace (generalCutOutputData data wf Aᶜ true)
        (p1218_stageFour_free_partition data wf U whole A) tail last V n) :
      proposition1218StageFourActualFixedTrace data U
        (⟨generalCutOutputData data wf Aᶜ false, tally⟩ :: tail) last V
        (n + if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0)

/-- Run the actual unique-boundary fixed-cut rule until no such upper
subset exists. The same generated native tallies satisfy a telescoped Four
budget and the GoodUD bound for the execution's actual UD-boundary count. -/
theorem p1218_stageFour_actual_fixed_iteration
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower) :
    ∃ (last : MoleculeData) (wfLast : last.WellFormed) (V : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)) (n : ℕ),
      proposition1218StageFourActualFixedTrace data U tallies last V n ∧
      V.state = Finset.univ ∧ last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      last.incidence.proposition1217IsUDMolecule wfLast.linePathWellFormed.bondOrientation V ∧
      last.incidence.NoCTopFixedEndIn V.state V.upper ∧
      last.incidence.proposition1218StageThreeOvProper wfLast.linePathWellFormed.bondOrientation V.state V.lower ∧
      (∀ A ⊆ V.upper, last.incidence.r106IsFullIn Finset.univ A → ∀ e : last.incidence.BondEdge,
        last.incidence.udIntactBondsBetween wfLast.linePathWellFormed.bondOrientation Finset.univ A (Finset.univ \ A) ≠ {e}) ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧ entry.2.thirtyThreeBCount = 0 ∧ entry.2.fortyFourCount = 0) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum +
        (Finset.univ.filter (fun c : last.incidence.BondComponent Finset.univ =>
          ∀ a ∈ last.incidence.toyBondComponentAtoms Finset.univ c, last.incidence.degreeIn Finset.univ a = 4)).card ≤
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card ∧
      (data.incidence.proposition1218GoodUDConnections U).card ≤
        (last.incidence.proposition1218GoodUDConnections V).card + 2 * n := by
  classical
  induction fuel : Fintype.card data.incidence.Atom using Nat.strong_induction_on generalizing data with
  | h bound ih =>
    by_cases more : ∃ A : Finset data.incidence.Atom,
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
          properLast, terminal, talliesValid, fourBudget, goodBudget⟩ :=
        ih (Fintype.card free.incidence.Atom) smaller free wfFree regFree noTwoFree native W rfl udFree noTopFree properFree rfl
      dsimp only [free, W] at fourBudget goodBudget
      refine ⟨last, wfLast, V, ⟨generalCutOutputData data wf Aᶜ false, tally⟩ :: tail,
        n + if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0,
        .cons data wf hbond U whole A inside full e boundary tally start trace,
        vWhole, regLast, noTwoLast, udLast, noTopLast, properLast, terminal, ?_, ?_, ?_⟩
      · intro entry member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨start, no33B, no44⟩
        · exact talliesValid entry member
      · simp only [List.map_cons, List.sum_cons]
        omega
      · by_cases boundaryUD : data.incidence.proposition1217IsUDConnection U e.val
        · rw [ite_eq_left boundaryUD] at loss ⊢
          omega
        · rw [ite_eq_right boundaryUD] at loss ⊢
          omega
    · refine ⟨data, wf, U, [], 0, .nil data U, whole, regular, noTwo, ud, noTop, proper, ?_, ?_, ?_, ?_⟩
      · intro A inside full e boundary
        exact more ⟨A, inside, full, e, boundary⟩
      · intro entry member
        cases member
      · simp only [List.map_nil, List.sum_nil, Nat.zero_add, le_refl]
      · simp only [Nat.mul_zero, Nat.add_zero, le_refl]

end Boltzmann.Molecule.RawIncidence
