module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFullPotential
public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedUp
public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedDown

/-!
# Same actual fixed-output tallies with a cumulative full-component budget

Keep the native UP or DOWN run and its chosen complete tally. Their exact
Four count is paid by original full components wholly removed, disjoint
from the original component identities of full actual free-remainder
components. This supplies a potential that telescopes across actual cuts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The same native DOWN tally pays its Four count and leaves the exact
actual free remainder within one original full-component budget. -/
theorem p1218_stageFour_actual_fixed_down_tally_potential
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {A : Finset data.incidence.Atom}
    (full : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (incoming : hbond.childAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let st0 : DownState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
    Fintype.card free.incidence.Atom = Aᶜ.card ∧
      Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
    ∃ (fin : DownState fixed.incidence) (t f p : ℕ)
        (tally : fixed.incidence.proposition1217Tally),
      fixed.incidence.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.fourCount = f ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      f ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4) ∧
        data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card ∧
      f + (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
        ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4)).card ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card := by
  classical
  obtain ⟨card, shrink, fin, t, f, p, tally, run, empty, start, count, no33B, no44, bound⟩ :=
    p1218_stageFour_actual_fixed_down_tally_four_bound data wf regular noTwo full boundary incoming
  exact ⟨card, shrink, fin, t, f, p, tally, run, empty, start, count, no33B, no44, bound,
    (Nat.add_le_add_right bound _).trans (p1218_stageFour_full_component_potential data wf hbond A full boundary)⟩

/-- The same native UP trace retains its ordered tally and all native Good
counters while paying Four pieces and the actual free full-component
remainder from one original potential. -/
theorem p1218_stageFour_actual_fixed_up_tally_potential
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {A : Finset data.incidence.Atom}
    (full : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (outgoing : hbond.parentAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let st0 : UpState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
    Fintype.card free.incidence.Atom = Aᶜ.card ∧
      Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
    ∃ (steps : List (UpState fixed.incidence × Finset fixed.incidence.Atom))
        (fin : UpState fixed.incidence) (tally : fixed.incidence.proposition1217Tally),
      fixed.incidence.ToyUpRun st0 steps fin ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.steps = fixed.incidence.proposition1218UpCutSteps steps ∧
      tally.fourCount = fixed.incidence.toyUpCount fixed.incidence.PieceIsFour steps ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4) ∧
        data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card ∧
      (∀ (d : ℕ) (D : fixed.incidence.SplittingData d),
        tally.goodCount D = fixed.incidence.toyUpCount (fun S B => fixed.incidence.IsGoodPiece S B D) steps) ∧
      tally.fourCount + (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
        ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4)).card ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card := by
  classical
  obtain ⟨card, shrink, steps, fin, tally, run, empty, start, recorded, count, no33B, no44, bound, good⟩ :=
    p1218_stageFour_actual_fixed_up_tally_four_bound data wf regular noTwo full boundary outgoing
  exact ⟨card, shrink, steps, fin, tally, run, empty, start, recorded, count, no33B, no44, bound, good,
    (Nat.add_le_add_right bound _).trans (p1218_stageFour_full_component_potential data wf hbond A full boundary)⟩

end Boltzmann.Molecule.RawIncidence
