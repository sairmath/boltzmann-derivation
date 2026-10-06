module

public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters

/-!
# Fullness along the actual general-cut free side

Paper Definition 3.2 and Definition 8.12: every fixed edge allocated to
the actual free output is inherited from the original fixed carrier.
Consequently a full original input has a full actual free child, for any
selection. This supplies the structural premise for repeated actual
free-before-fixed native source insertion, without assuming child fullness.
No empty component, fixed-side output or edge form is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualGeneralFreeFullness

open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers TerminalFreeFixedEndsAreTop

noncomputable section

/-- The genuine free output of a full input remains full, including all
empty components. The actual fixed child need not be full. -/
theorem generalCutOutput_free_isFull (data : MoleculeData)
    (wellFormed : data.WellFormed) (selection : Finset data.incidence.Atom)
    (full : data.IsFull) :
    (generalCutOutputData data wellFormed selection true).IsFull := by
  classical
  let free := generalCutOutputData data wellFormed selection true
  apply free.incidence.isFull_iff_no_fixedEnd.mpr
  intro edge form
  have member : edge ∈ free.incidence.fixedEndEdges :=
    (free.incidence.mem_fixedEndEdges edge).mpr form
  let whole := generalCutOutputEdgeEquiv data wellFormed selection true edge
  have fixed : whole.val ∈ (generalCutData data wellFormed selection).incidence.fixedEndEdges :=
    (generalCutOutputEdgeEquiv_fixed_iff data wellFormed selection true edge).mp member
  have allocated : GeneralCutEdgeFree data wellFormed selection whole.val :=
    of_decide_eq_true (generalCutOutputEdgeEquiv_allocation data wellFormed selection true edge)
  obtain ⟨original, _⟩ := generalCut_free_fixed_inherited
    data wellFormed selection whole.val fixed allocated
  exact (data.incidence.isFull_iff_no_fixedEnd.mp full original.val)
    ((data.incidence.mem_fixedEndEdges original.val).mp original.property)

end

end Boltzmann.Molecule.ActualGeneralFreeFullness
