module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedUp
public import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedUp

/-!
# Native UP tally for an actual isolated upper output

An empty source boundary supplies actual isolation. The original no-top
condition then restricts to the isolated subset, and the shared actual
fixed-output UP producer generates its native complete tally and exact
ordered counters. No degree-four hypothesis on the isolated subset is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- An empty whole-state boundary excludes every post-cut bond adjacency
from the selected subset to its complement. -/
theorem p1218_stageFour_empty_boundary_isolated
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    ∀ a ∈ A, ∀ b ∈ Finset.univ \ A, ¬ M.PostCutBondAdjacent Finset.univ a b := by
  intro a inside b outside adjacent
  obtain ⟨edge, intact, via | via⟩ := adjacent
  · let bond : M.BondEdge := ⟨edge, via.1⟩
    have member : bond ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) bond).mpr
      refine ⟨Or.inl ⟨?_, ?_⟩, intact⟩
      · exact hbond.eq_parentAtom_of_parentVia via ▸ inside
      · exact hbond.eq_childAtom_of_parentVia via ▸ outside
    exact Finset.notMem_empty bond (boundary ▸ member)
  · let bond : M.BondEdge := ⟨edge, via.1⟩
    have member : bond ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) bond).mpr
      refine ⟨Or.inr ⟨?_, ?_⟩, intact⟩
      · exact hbond.eq_parentAtom_of_parentVia via ▸ outside
      · exact hbond.eq_childAtom_of_parentVia via ▸ inside
    exact Finset.notMem_empty bond (boundary ▸ member)

/-- A nonempty isolated upper subset produces a complete native UP tally
on its actual standalone output, with the same ordered cuts and all native
Good counters. The chosen Four count charges only original full components
inside that subset; the actual free complement is strictly smaller. -/
theorem p1218_stageFour_actual_isolated_up_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper) (nonempty : A.Nonempty)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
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
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
        data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card ∧
      ∀ (d : ℕ) (D : fixed.incidence.SplittingData d),
        tally.goodCount D =
          fixed.incidence.toyUpCount (fun S B => fixed.incidence.IsGoodPiece S B D) steps := by
  have isolated : ∀ a ∈ A, ∀ b ∈ U.state \ A, ¬ data.incidence.PostCutBondAdjacent U.state a b := by
    rw [whole]
    exact p1218_stageFour_empty_boundary_isolated data.incidence hbond A boundary
  have source := p1218_stageFour_isolated_noTop_equiv wf.linePathWellFormed noTop inside isolated
  exact p1218_actual_fixed_up_tally_of_noTop data wf regular noTwo nonempty source.1

end Boltzmann.Molecule.RawIncidence
