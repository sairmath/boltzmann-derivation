module

public import Boltzmann.Molecule.Cutting.Prop1213YForest
public import Boltzmann.Molecule.Cutting.Prop1215ThreeC

/-!
# The actual Y retains its selected middle components

Definition 12.13 selects whole middle components. Its actual union is
closed under middle bonds, and the component of each of its atoms is
exactly the original selected component. Consequently each Y component
meets at most one of the original crossing lines. These are source
properties proved from the definition, not additional geometry inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

/-- The original Definition 12.13 Y is closed under bonds in its middle. -/
theorem q1213_actual_Y_component_closed
    {data : LayerData M} (R : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line) (lower : Option (ThinLayer data.bounds))
    (upper : ThinLayer data.bounds) :
    ∀ a ∈ proposition1213Y R hbond crossingSet lineSet lower upper,
      ∀ b ∈ layerSelectionMiddle R lower upper, M.BondAdjacent a b →
        b ∈ proposition1213Y R hbond crossingSet lineSet lower upper := by
  intro a member b inside adjacent
  rw [proposition1213Y, Finset.mem_biUnion] at member ⊢
  obtain ⟨c, selected, member⟩ := member
  refine ⟨c, selected, ?_⟩
  obtain ⟨alive, atomClass⟩ := (M.mem_componentOfClass _ c a).mp member
  exact (M.mem_componentOfClass _ c b).mpr ⟨inside,
    ((M.bondComponentMk_eq_iff _ ⟨b, inside⟩ ⟨a, alive⟩).mpr
      (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm adjacent))).trans atomClass⟩

/-- Each component of the actual Y is exactly a selected original middle
component, including its unique-crossing-line and acyclicity predicate. -/
theorem q1213_actual_Y_component_selected
    {data : LayerData M} (R : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line) (lower : Option (ThinLayer data.bounds))
    (upper : ThinLayer data.bounds)
    (anchor : M.AtomIn (proposition1213Y R hbond crossingSet lineSet lower upper)) :
    ∃ c : M.BondComponent (layerSelectionMiddle R lower upper),
      proposition1213IsYComponent hbond crossingSet lineSet
        (M.componentOfClass (layerSelectionMiddle R lower upper) c) ∧
      M.connectedComponentAtomsAt (proposition1213Y R hbond crossingSet lineSet lower upper) anchor =
        M.componentOfClass (layerSelectionMiddle R lower upper) c := by
  let Y := proposition1213Y R hbond crossingSet lineSet lower upper
  let middle := layerSelectionMiddle R lower upper
  have subset : Y ⊆ middle := proposition1213Y_subset R hbond crossingSet lineSet lower upper
  have closed := q1213_actual_Y_component_closed R hbond crossingSet lineSet lower upper
  have member : anchor.val ∈ proposition1213Y R hbond crossingSet lineSet lower upper := anchor.property
  simp only [proposition1213Y, Finset.mem_biUnion] at member
  obtain ⟨c, selected, originalMember⟩ := member
  obtain ⟨anchorMiddle, anchorClass⟩ := (M.mem_componentOfClass middle c anchor.val).mp originalMember
  refine ⟨c, (Finset.mem_filter.mp selected).2, ?_⟩
  ext b
  constructor
  · intro member
    obtain ⟨inY, path⟩ := (M.mem_connectedComponentAtomsAt Y anchor b).mp member
    have originalPath := M.forestUnion_sameBondComponentWithin_mono subset path
    exact (M.mem_componentOfClass middle c b).mpr ⟨subset inY,
      ((M.bondComponentMk_eq_iff middle ⟨b, subset inY⟩ ⟨anchor.val, anchorMiddle⟩).mpr
        (Relation.EqvGen.symm _ _ originalPath)).trans anchorClass⟩
  · intro member
    obtain ⟨inMiddle, atomClass⟩ := (M.mem_componentOfClass middle c b).mp member
    have path : M.SameBondComponentWithin middle ⟨anchor.val, anchorMiddle⟩ ⟨b, inMiddle⟩ :=
      (M.bondComponentMk_eq_iff middle _ _).mp (anchorClass.trans atomClass.symm)
    have inY : b ∈ Y := (M.opt1_mem_of_sameBondComponent closed path).mp anchor.property
    exact (M.mem_connectedComponentAtomsAt Y anchor b).mpr
      ⟨inY, M.opt1_sameBondComponent_restrict closed path anchor.property inY⟩

/-- The unique-line clause required by Proposition 12.15 follows from the
actual Definition 12.13 Y for every subset of its original crossing set. -/
theorem q1213_actual_Y_meets_unique_line
    {data : LayerData M} (R : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet S : Finset M.Line) (subset : S ⊆ crossingSet)
    (lower : Option (ThinLayer data.bounds)) (upper : ThinLayer data.bounds) :
    tc15YMeetsUniqueLine M (proposition1213Y R hbond crossingSet lineSet lower upper) S := by
  intro anchor p q pS qS meetP meetQ
  obtain ⟨c, selected, componentEq⟩ :=
    q1213_actual_Y_component_selected R hbond crossingSet lineSet lower upper anchor
  obtain ⟨line, _, onlyLine⟩ := selected.1
  rw [componentEq] at meetP meetQ
  have pOnly : p ∈ crossingSet.filter (fun r => M.LineIntersectsAtomSet (M.componentOfClass _ c) r) :=
    Finset.mem_filter.mpr ⟨subset pS, meetP⟩
  have qOnly : q ∈ crossingSet.filter (fun r => M.LineIntersectsAtomSet (M.componentOfClass _ c) r) :=
    Finset.mem_filter.mpr ⟨subset qS, meetQ⟩
  rw [onlyLine, Finset.mem_singleton] at pOnly qOnly
  exact pOnly.trans qOnly.symm

end Boltzmann.Molecule.RawIncidence
