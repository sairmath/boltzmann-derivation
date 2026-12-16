module

public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Molecule.Cutting.Proposition1124
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# The actual Definition 12.13 Y is a forest

Y is the union of exactly the selected original middle components. Each
selected component is acyclic by its defining predicate. Every component
of Y lies in the selected middle component containing one of its atoms,
since its Y paths remain middle paths. Forest monotonicity and the original
component decomposition therefore prove Y itself is a forest, without a
source-forest certificate for Y.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

/-- Definition 12.13's actual union Y is a forest by its selected
components' acyclicity, with no extra Y forest hypothesis. -/
theorem q1213_actual_Y_isForest
    {data : LayerData M} (R : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line) (lower : Option (ThinLayer data.bounds))
    (upper : ThinLayer data.bounds) :
    M.IsForestIn hbond (proposition1213Y R hbond crossingSet lineSet lower upper) := by
  let Y := proposition1213Y R hbond crossingSet lineSet lower upper
  let middle := layerSelectionMiddle R lower upper
  have subset : Y ⊆ middle := proposition1213Y_subset R hbond crossingSet lineSet lower upper
  apply M.p1124_isForestIn_of_components hbond Y
  intro c
  let anchor := M.bondComponentRepresentative Y c
  have inY := anchor.property
  change anchor.val ∈ proposition1213Y R hbond crossingSet lineSet lower upper at inY
  rw [proposition1213Y, Finset.mem_biUnion] at inY
  obtain ⟨original, selected, anchorMember⟩ := inY
  have sourceForest : M.IsForestIn hbond (M.componentOfClass middle original) :=
    (M.isForestIn_iff_not_isCyclic hbond _).mpr (Finset.mem_filter.mp selected).2.2
  have contained : M.componentOfClass Y c ⊆ M.componentOfClass middle original := by
    intro a member
    obtain ⟨alive, atomClass⟩ := (M.mem_componentOfClass Y c a).mp member
    have center : M.atomBondComponent Y anchor = c := Quotient.out_eq c
    have connected : M.SameBondComponentWithin Y ⟨a, alive⟩ anchor :=
      (M.bondComponentMk_eq_iff Y _ _).mp (atomClass.trans center.symm)
    have path := M.forestUnion_sameBondComponentWithin_mono subset connected
    obtain ⟨anchorMiddle, originalClass⟩ := (M.mem_componentOfClass middle original anchor.val).mp anchorMember
    exact (M.mem_componentOfClass middle original a).mpr
      ⟨subset alive, ((M.bondComponentMk_eq_iff middle ⟨a, subset alive⟩ ⟨anchor.val, anchorMiddle⟩).mpr path).trans originalClass⟩
  exact (M.isForestIn_iff_not_isCyclic hbond _).mp
    (M.opt1_isForestIn_of_subset hbond contained sourceForest)

end Boltzmann.Molecule.RawIncidence
