module

public import Boltzmann.Molecule.Cutting.ToyDownFourComponents
public import Boltzmann.Molecule.Cutting.ToyCutUpActual
public import Boltzmann.Molecule.Cutting.ToyCutDownActual

/-!
# Four bounds on the actual outputs of the same supplied runs

The existing pointwise shape correspondences give exact equalities between
the actual filtered output counts and the original run counters. Applying
the global trace bounds to these counters keeps the supplied run and action
encoding, including on disconnected inputs. No new componentwise runs are
selected, and NoTwo remains explicit in the actual shape transfer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- The same actual UP outputs obey the original full-component bound. -/
theorem toyCutUp_actual_four_le_full_components (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (h104 : data.incidence.NoTwoOvSegments) (hnoTop : data.incidence.NoCTopFixedEnd)
    {fin : RawIncidence.UpState data.incidence}
    {steps : List (RawIncidence.UpState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyUpRun data.incidence.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    ((data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops).outputs.filter fun output =>
        decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4)).card := by
  rw [(data.toyCutUp_actual_outputs hdata hC hdata.atomsHaveTwoTopPorts
    hdata.atomsHaveTwoBottomPorts h104 hnoTop run paired).2.1]
  exact data.incidence.toyUp_four_count_le_full_components hdata.linePathWellFormed
    hdata.parentAcyclic hC hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts hnoTop run

/-- The actual UP Four count is at most the original total component count. -/
theorem toyCutUp_actual_four_le_components (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (h104 : data.incidence.NoTwoOvSegments) (hnoTop : data.incidence.NoCTopFixedEnd)
    {fin : RawIncidence.UpState data.incidence}
    {steps : List (RawIncidence.UpState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyUpRun data.incidence.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    ((data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops).outputs.filter fun output =>
        decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length ≤
      data.incidence.bondComponentNumber Finset.univ := by
  exact (data.toyCutUp_actual_four_le_full_components hdata hC h104 hnoTop run paired).trans
    (Finset.card_filter_le _ _)

/-- The same actual DOWN outputs obey the original full-component bound;
only the control relation is reversed, not the actual outputs. -/
theorem toyCutDown_actual_four_le_full_components (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (h104 : data.incidence.NoTwoOvSegments)
    (hnoBottom : data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ)
    {fin : RawIncidence.UpState data.incidence.toyReverse}
    {steps : List (RawIncidence.UpState data.incidence.toyReverse × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyDownRun data.incidence.toyReverse.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    ((data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops).outputs.filter fun output =>
        decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4)).card := by
  rw [(data.toyCutDown_actual_outputs hdata hC hdata.atomsHaveTwoTopPorts
    hdata.atomsHaveTwoBottomPorts h104 hnoBottom run paired).2.1]
  exact data.incidence.toyDown_four_count_le_full_components hdata.linePathWellFormed
    hdata.parentAcyclic hC hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hnoBottom run

end Boltzmann.Molecule.MoleculeData
