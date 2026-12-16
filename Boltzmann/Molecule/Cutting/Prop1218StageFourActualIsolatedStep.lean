module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedGood
public import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedPotential

/-!
# Complete actual isolated-upper step with one generated native UP tally

The same source-produced UP execution supplies the isolated tally. Combine
its removed-component Four charge with the actual remainder's disjoint
full-component budget, zero GoodUD loss and complete structural invariants.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- A nonempty isolated upper subset produces one actual native tally and
a strictly smaller actual free remainder, with the structural invariants,
zero GoodUD loss and a shared original full-component budget. -/
theorem p1218_stageFour_actual_isolated_step
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
    (nonempty : A.Nonempty)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.IsRegular ∧ free.incidence.NoTwoOvSegments ∧
    free.incidence.proposition1217IsUDMolecule native W ∧
    free.incidence.NoCTopFixedEndIn W.state W.upper ∧
    free.incidence.proposition1218StageThreeOvProper native W.state W.lower ∧
    Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
    (data.incidence.proposition1218GoodUDConnections U).card ≤
      (free.incidence.proposition1218GoodUDConnections W).card ∧
    ∃ tally : fixed.incidence.proposition1217Tally,
      tally.start = Finset.univ ∧ tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount + (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
        ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4)).card ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card := by
  classical
  intro fixed free native W
  obtain ⟨_, shrink, steps, fin, tally, _, _, start, _, _, no33B, no44, charge, _⟩ :=
    p1218_stageFour_actual_isolated_up_tally data wf regular noTwo hbond U whole noTop A inside nonempty boundary
  obtain ⟨regFree, noTwoFree, udFree, noTopFree, properFree⟩ :=
    p1218_stageFour_isolated_free_structure data wf regular noTwo hbond U whole ud noTop proper A inside boundary
  have potential := p1218_stageFour_isolated_full_component_potential data wf hbond A boundary
  refine ⟨regFree, noTwoFree, udFree, noTopFree, properFree, shrink,
    p1218_stageFour_isolated_goodUD_le data wf hbond U whole A inside boundary,
    tally, start, no33B, no44, ?_⟩
  exact (Nat.add_le_add_right charge _).trans potential

end Boltzmann.Molecule.RawIncidence
