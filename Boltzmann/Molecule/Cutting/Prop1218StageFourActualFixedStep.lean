module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedPotential
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeProper
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeGoodLoss

/-!
# A complete actual Stage 4 unique-boundary fixed-cut step

The source boundary direction chooses the already proved native UP or
DOWN producer. Keep its complete elementary tally and actual free output.
The same output retains UD structure, lower properness, regularity and the
no-two condition, has fewer atoms, and carries the derived GoodUD loss and
full-component potential needed for the next actual step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The source unique-boundary fixed-cut operation produces its actual
elementary tally and its next actual UD state together. All preservation
and counting conclusions are derived on that same new carrier. -/
theorem p1218_stageFour_actual_fixed_step
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
    (full : data.incidence.r106IsFullIn Finset.univ A) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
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
      (free.incidence.proposition1218GoodUDConnections W).card +
        (if data.incidence.proposition1217IsUDConnection U e.val then 2 else 0) ∧
    ∃ tally : fixed.incidence.proposition1217Tally,
      tally.start = Finset.univ ∧ tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount + (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
        ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4)).card ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card := by
  classical
  intro fixed free native W
  have producer : Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
      ∃ tally : fixed.incidence.proposition1217Tally,
        tally.start = Finset.univ ∧ tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
        tally.fourCount + (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
          ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4)).card ≤
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card := by
    have member : e ∈ data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      rw [boundary]
      exact Finset.mem_singleton_self _
    obtain ⟨outgoing | incoming, _⟩ :=
      (data.incidence.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) e).mp member
    · obtain ⟨_, shrink, steps, fin, tally, _, _, start, _, _, no33B, no44, _, _, potential⟩ :=
        p1218_stageFour_actual_fixed_up_tally_potential data wf regular noTwo full boundary outgoing.1
      exact ⟨shrink, tally, start, no33B, no44, potential⟩
    · obtain ⟨_, shrink, fin, t, f, p, tally, _, _, start, count, no33B, no44, _, potential⟩ :=
        p1218_stageFour_actual_fixed_down_tally_potential data wf regular noTwo full boundary incoming.2
      refine ⟨shrink, tally, start, no33B, no44, ?_⟩
      rw [count]
      exact potential
  obtain ⟨nativeUD, nativeNoTop⟩ :=
    p1218_stageFour_free_partition_isUD data wf U whole ud noTop A inside boundary
  exact ⟨generalCutOutputData_isRegular data wf Aᶜ regular true,
    p1218_actual_output_noTwoOvSegments data wf noTwo Aᶜ true,
    nativeUD, nativeNoTop, p1218_stageFour_free_lower_proper data wf hbond U whole proper A boundary,
    producer.1, p1218_stageFour_free_goodUD_loss data wf hbond U whole A inside boundary, producer.2⟩

end Boltzmann.Molecule.RawIncidence
