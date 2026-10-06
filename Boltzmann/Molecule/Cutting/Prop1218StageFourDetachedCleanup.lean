module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourDetachedRawCleanup

/-!
# Complete actual detached-lower cleanup with the same physical invariants

The one source-selected cleanup retains all Good UD connections and the
original upper exclusions needed by Definition 13.12. Its actual free
partition remains a UD molecule with proper lower layer, no top fixed end,
no upper two-connection, and no weak lower degeneracy under the prescribed
physical data. An empty selected carrier has an empty native tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- One actual cleanup, including the empty case, generates its native tally
and preserves the Good/full/physical budgets while satisfying all structural
clauses (i)--(ii) of Definition 13.12 on its same terminal molecule. -/
theorem p1218_stageFour_detached_lower_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noConnections : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0) :
    let A := p1218_stageFour_detached_lower_carrier data.incidence U.lower
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let freeD := p1218_actual_output_splittingData data wf Aᶜ true D
    ∃ tally : fixed.incidence.proposition1217Tally,
      tally.start = Finset.univ ∧ tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
        ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} ∧
      free.incidence.IsRegular ∧ free.incidence.NoTwoOvSegments ∧
      free.incidence.proposition1217IsUDMolecule native W ∧
      free.incidence.NoCTopFixedEndIn W.state W.upper ∧
      free.incidence.proposition1218StageThreeOvProper native W.state W.lower ∧
      free.incidence.proposition1218SourceUpperTwoConnections W = ∅ ∧
      free.incidence.definition1216WeakDegeneracyCount freeD W.lower = 0 ∧
      (data.incidence.proposition1218GoodUDConnections U).card ≤
        (free.incidence.proposition1218GoodUDConnections W).card ∧
      free.incidence.proposition1217FullComponentNumber W ≤ data.incidence.proposition1217FullComponentNumber U ∧
      (∀ c : free.incidence.BondComponent W.lower,
        (∀ a ∈ free.incidence.componentOfClass W.lower c, free.incidence.degreeIn W.state a = 4) →
        (free.incidence.udIntactBondsBetween native W.state (free.incidence.componentOfClass W.lower c) W.upper).Nonempty) := by
  intro A fixed free W native freeD
  obtain ⟨tally, start, noB, no44, cost, regFree, noTwoFree, udFree, noTopFree, properFree,
    noConnectionsFree, good, fullBudget, connected⟩ :=
    p1218_stageFour_detached_lower_raw_cleanup data wf regular noTwo hbond U whole ud noTop proper noConnections
  have boundary := (p1218_stageFour_detached_lower_carrier_properties data.incidence hbond U.lower).2.2
  have small : (data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A)).card ≤ 1 := by
    rw [boundary, Finset.card_empty]
    exact Nat.zero_le _
  have weakBound : free.incidence.definition1216WeakDegeneracyCount freeD W.lower ≤
      data.incidence.definition1216WeakDegeneracyCount D U.lower :=
    p1218_stageFour_physical_weak_count_le data wf hbond A small D U.lower
  have noWeakFree : free.incidence.definition1216WeakDegeneracyCount freeD W.lower = 0 := by omega
  exact ⟨tally, start, noB, no44, cost, regFree, noTwoFree, udFree, noTopFree, properFree,
    noConnectionsFree, noWeakFree, good, fullBudget, connected⟩

end Boltzmann.Molecule.RawIncidence
