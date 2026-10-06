module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourDetachedLower

/-!
# The phase-independent actual detached-lower cleanup

The existing source-selected cleanup constructs the same native tally and
retained geometry without phase-data hypotheses. Its full/good budgets and
Definition 13.12 connectivity follow from the actual isolated cut. Physical
weak-degeneracy preservation is a separate corollary of this one execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- One actual detached-lower cleanup supplies its native tally, full/good
budgets and terminal geometry, including the empty selected carrier. -/
theorem p1218_stageFour_detached_lower_raw_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noConnections : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    :
    let A := p1218_stageFour_detached_lower_carrier data.incidence U.lower
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    ∃ tally : fixed.incidence.proposition1217Tally,
      tally.start = Finset.univ ∧ tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
        ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} ∧
      free.incidence.IsRegular ∧ free.incidence.NoTwoOvSegments ∧
      free.incidence.proposition1217IsUDMolecule native W ∧
      free.incidence.NoCTopFixedEndIn W.state W.upper ∧
      free.incidence.proposition1218StageThreeOvProper native W.state W.lower ∧
      free.incidence.proposition1218SourceUpperTwoConnections W = ∅ ∧
      (data.incidence.proposition1218GoodUDConnections U).card ≤
        (free.incidence.proposition1218GoodUDConnections W).card ∧
      free.incidence.proposition1217FullComponentNumber W ≤ data.incidence.proposition1217FullComponentNumber U ∧
      (∀ c : free.incidence.BondComponent W.lower,
        (∀ a ∈ free.incidence.componentOfClass W.lower c, free.incidence.degreeIn W.state a = 4) →
        (free.incidence.udIntactBondsBetween native W.state (free.incidence.componentOfClass W.lower c) W.upper).Nonempty) := by
  intro A fixed free W native
  obtain ⟨inside, _full, boundary⟩ :=
    p1218_stageFour_detached_lower_carrier_properties data.incidence hbond U.lower
  obtain ⟨regFree, noTwoFree, udFree, noTopFree, properFree⟩ :=
    p1218_isolated_free_structure data wf regular noTwo hbond U whole ud noTop proper A boundary
  have noConnectionsFree : free.incidence.proposition1218SourceUpperTwoConnections W = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    have connection := (Finset.mem_filter.mp member).2
    have implemented := (proposition1218_sourceUpperTwoConnection_iff
      (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed noTwoFree W udFree.2.2.2.2 a).mp connection
    have original := proposition1218_sourceUpperTwoConnection_of_general noTwo
      (p1218_stageFour_actual_twoConnection_original data wf U whole A a implemented)
    have originalMember : (generalCutOutputAtomEquiv data wf Aᶜ true a).val ∈
        data.incidence.proposition1218SourceUpperTwoConnections U :=
      Finset.mem_filter.mpr ⟨original.1, original⟩
    exact Finset.notMem_empty _ (noConnections ▸ originalMember)
  have good := p1218_isolated_one_layer_goodUD_le data wf hbond U whole A (Or.inr inside) boundary
  have fullBudget := p1218_stageFour_isolated_full_upper_potential data wf hbond U whole A boundary
  have tallyExists : ∃ tally : fixed.incidence.proposition1217Tally,
      tally.start = Finset.univ ∧ tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
        ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} := by
    by_cases nonempty : A.Nonempty
    · obtain ⟨tally, start, noB, no44, cost, _connected⟩ :=
        p1218_stageFour_detached_lower_actual_tally data wf regular noTwo hbond U whole nonempty
      exact ⟨tally, start, noB, no44, cost⟩
    · have emptyA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
      have emptyNative : (Finset.univ : Finset fixed.incidence.Atom) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a _
        have selected := (generalCutOutputAtomEquiv data wf Aᶜ false a).property
        simp only [emptyA, Finset.compl_empty, Finset.mem_univ, decide_true] at selected
        cases selected
      let tally : fixed.incidence.proposition1217Tally := {
        start := Finset.univ
        steps := []
        piece_subset := by simp
        elementary := by simp
        chain := List.isChain_nil
        head := by simp
        complete := emptyNative }
      exact ⟨tally, rfl, rfl, rfl, Nat.zero_le _⟩
  obtain ⟨tally, start, noB, no44, cost⟩ := tallyExists
  exact ⟨tally, start, noB, no44, cost, regFree, noTwoFree, udFree, noTopFree, properFree,
    noConnectionsFree, good, fullBudget,
    p1218_stageFour_detached_lower_actual_connected data wf hbond U whole⟩

end Boltzmann.Molecule.RawIncidence
