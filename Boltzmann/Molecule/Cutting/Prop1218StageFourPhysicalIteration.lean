module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualIteration
public import Boltzmann.Molecule.Cutting.Prop1218StageFourPhysicalWeakDegeneracy

/-!
# Same physical data along the generated actual Stage 4 execution

The physical execution uses exactly the recorded actual output carrier and
tally at every structural step. Its next splitting data is the physical
output reader applied to that step's current data, including literal signed
clocks and restricted history. The weak-degeneracy budget is derived along
this same execution rather than imposed on its terminal data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Actual Stage 4 execution with the prescribed physical data at each
successive free output. Numerical and terminal bounds are not trace fields. -/
inductive proposition1218StageFourPhysicalTrace (d : ℕ) :
    (data : MoleculeData) → data.incidence.proposition1217UD → data.incidence.SplittingData d →
    List (Σ output : MoleculeData, output.incidence.proposition1217Tally) →
    (last : MoleculeData) → last.incidence.proposition1217UD → last.incidence.SplittingData d → ℕ → Prop
  | nil (data : MoleculeData) (U : data.incidence.proposition1217UD) (D : data.incidence.SplittingData d) :
      proposition1218StageFourPhysicalTrace d data U D [] data U D 0
  | fixed (data : MoleculeData) (wf : data.WellFormed)
      (hbond : data.incidence.BondOrientationWellFormed)
      (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
      (D : data.incidence.SplittingData d)
      (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
      (full : data.incidence.r106IsFullIn Finset.univ A) (e : data.incidence.BondEdge)
      (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
      (tally : (generalCutOutputData data wf Aᶜ false).incidence.proposition1217Tally)
      (start : tally.start = Finset.univ)
      {tail : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)}
      {last : MoleculeData} {V : last.incidence.proposition1217UD}
      {lastD : last.incidence.SplittingData d} {n : ℕ}
      (rest : proposition1218StageFourPhysicalTrace d (generalCutOutputData data wf Aᶜ true)
        (p1218_stageFour_free_partition data wf U whole A)
        (p1218_actual_output_splittingData data wf Aᶜ true D) tail last V lastD n) :
      proposition1218StageFourPhysicalTrace d data U D
        (⟨generalCutOutputData data wf Aᶜ false, tally⟩ :: tail) last V lastD
        (n + if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0)
  | isolated (data : MoleculeData) (wf : data.WellFormed)
      (hbond : data.incidence.BondOrientationWellFormed)
      (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
      (D : data.incidence.SplittingData d)
      (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper) (nonempty : A.Nonempty)
      (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
      (tally : (generalCutOutputData data wf Aᶜ false).incidence.proposition1217Tally)
      (start : tally.start = Finset.univ)
      {tail : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)}
      {last : MoleculeData} {V : last.incidence.proposition1217UD}
      {lastD : last.incidence.SplittingData d} {n : ℕ}
      (rest : proposition1218StageFourPhysicalTrace d (generalCutOutputData data wf Aᶜ true)
        (p1218_stageFour_free_partition data wf U whole A)
        (p1218_actual_output_splittingData data wf Aᶜ true D) tail last V lastD n) :
      proposition1218StageFourPhysicalTrace d data U D
        (⟨generalCutOutputData data wf Aᶜ false, tally⟩ :: tail) last V lastD n

/-- Every given actual execution generates a physical execution on the
same native carriers and tally list, with no increase of lower weak count. -/
theorem p1218_stageFour_actual_trace_physical
    {data last : MoleculeData} {U : data.incidence.proposition1217UD}
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualTrace data U tallies last V n)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    ∃ lastD : last.incidence.SplittingData d,
      proposition1218StageFourPhysicalTrace d data U D tallies last V lastD n ∧
      last.incidence.definition1216WeakDegeneracyCount lastD V.lower ≤
        data.incidence.definition1216WeakDegeneracyCount D U.lower := by
  classical
  induction trace with
  | nil data U => exact ⟨D, .nil data U D, le_refl _⟩
  | fixed data wf hbond U whole A inside full e boundary tally start rest ih =>
      obtain ⟨lastD, physical, budget⟩ := ih (p1218_actual_output_splittingData data wf Aᶜ true D)
      have small : (data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A)).card ≤ 1 := by
        rw [boundary]
        exact (Finset.card_singleton e).le
      have oneStep := p1218_stageFour_physical_weak_count_le data wf hbond A small D U.lower
      exact ⟨lastD, .fixed data wf hbond U whole D A inside full e boundary tally start physical,
        budget.trans oneStep⟩
  | isolated data wf hbond U whole A inside nonempty boundary tally start rest ih =>
      obtain ⟨lastD, physical, budget⟩ := ih (p1218_actual_output_splittingData data wf Aᶜ true D)
      have small : (data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A)).card ≤ 1 := by
        rw [boundary, Finset.card_empty]
        exact Nat.zero_le _
      have oneStep := p1218_stageFour_physical_weak_count_le data wf hbond A small D U.lower
      exact ⟨lastD, .isolated data wf hbond U whole D A inside nonempty boundary tally start physical,
        budget.trans oneStep⟩

/-- Generate the same actual mixed execution once and equip that execution
with its physical data and terminal lower weak budget, retaining all structural
terminal conditions and both initial component budgets. -/
theorem p1218_stageFour_actual_iteration_physical
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    ∃ (last : MoleculeData) (wfLast : last.WellFormed) (V : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)) (n : ℕ) (lastD : last.incidence.SplittingData d),
      proposition1218StageFourActualTrace data U tallies last V n ∧
      proposition1218StageFourPhysicalTrace d data U D tallies last V lastD n ∧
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
          2 * Fintype.card (data.incidence.BondComponent U.upper) ∧
      last.incidence.definition1216WeakDegeneracyCount lastD V.lower ≤
        data.incidence.definition1216WeakDegeneracyCount D U.lower := by
  classical
  obtain ⟨last, wfLast, V, tallies, n, trace, vWhole, regLast, noTwoLast, udLast, noTopLast,
      properLast, terminal, noIsolated, valid, fullBudget, goodBudget, upperBudget, initialGood⟩ :=
    p1218_stageFour_actual_iteration data wf regular noTwo hbond U whole ud noTop proper
  obtain ⟨lastD, physical, weakBudget⟩ := p1218_stageFour_actual_trace_physical trace D
  exact ⟨last, wfLast, V, tallies, n, lastD, trace, physical, vWhole, regLast, noTwoLast,
    udLast, noTopLast, properLast, terminal, noIsolated, valid, fullBudget, goodBudget,
    upperBudget, initialGood, weakBudget⟩

end Boltzmann.Molecule.RawIncidence
