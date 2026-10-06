module

public import Boltzmann.Molecule.Cutting.ToyUpFourComponents
public import Boltzmann.Molecule.Cutting.ToyReverseComponents
public import Boltzmann.Molecule.Cutting.ToyDown

/-!
# Full-component Four bound for the same global DOWN run

The UP trace bound is applied only to DOWN's existing reversed control
relation. The recorded Four predicate, original component identities and
pointwise initial degrees are then transported back to the original
incidence. No actual molecule or output reader is direction-reversed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- A global DOWN run emits at most one Four per original full atom
component, with no connectedness or termination assumption. -/
theorem toyDown_four_count_le_full_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hnoBottom : M.NoCBottomFixedEndIn Finset.univ Finset.univ)
    {fin : M.toyReverse.UpState}
    {steps : List (M.toyReverse.UpState × Finset M.Atom)}
    (run : M.ToyDownRun M.toyReverse.initialUpState steps fin) :
    M.toyReverse.toyUpCount M.PieceIsFour steps ≤
      (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
        ∀ a ∈ M.toyBondComponentAtoms Finset.univ c,
          M.degreeIn Finset.univ a = 4)).card := by
  have h := M.toyReverse.toyUp_four_count_le_full_components
    (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic hacyclic)
    hC (M.toyReverse_twoTopPorts hbottom) (M.toyReverse_twoBottomPorts htop)
    (M.toyReverse_noCTopFixedEnd hnoBottom) run
  rw [M.toyDown_count_congr _ _ (M.toyReverse_pieceIsFour hC),
    M.toyReverse_full_bondComponent_count hC] at h
  exact h

/-- Forgetting the full-component restriction gives the original total
component upper bound for that same DOWN run. -/
theorem toyDown_four_count_le_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hnoBottom : M.NoCBottomFixedEndIn Finset.univ Finset.univ)
    {fin : M.toyReverse.UpState}
    {steps : List (M.toyReverse.UpState × Finset M.Atom)}
    (run : M.ToyDownRun M.toyReverse.initialUpState steps fin) :
    M.toyReverse.toyUpCount M.PieceIsFour steps ≤ M.bondComponentNumber Finset.univ := by
  exact (M.toyDown_four_count_le_full_components hpath hacyclic hC htop hbottom
    hnoBottom run).trans (Finset.card_filter_le _ _)

end Boltzmann.Molecule.RawIncidence
