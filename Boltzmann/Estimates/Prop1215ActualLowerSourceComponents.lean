module

public import Boltzmann.Estimates.Prop1215ActualPartitionOrder

/-!
# Original lower-component readers for the actual terminal partition

The actual terminal state lies in the three-part band with the isolated
selection removed. Each lower atom therefore belongs to the original V
and its original thin-layer component has an upper-or-Y attachment.
The lower partition is also closed under its surviving thin-layer bond
components. These facts use the literal partition and no segment zones.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Every actual terminal lower atom retains the source V membership
and hence the original component's upper-or-Y attachment. -/
theorem q1215_actual_lower_source_attachment
    {M : RawIncidence} (C : M.Opt1Setup) (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    {S : Finset M.Atom} (inside : S ⊆ C.band \ C.isolated)
    {a : M.Atom} (lower : a ∈ C.downSet S) :
    ∃ atLower : a ∈ C.refinement.atomsAtThin C.zetaD,
      (M.udBondsBetween C.hbond
        (M.componentOfAtomIn (C.refinement.atomsAtThin C.zetaD) ⟨a, atLower⟩)
        C.upTarget).Nonempty := by
  rw [q1215_actual_downSet_eq C zetaOrdered middle (inside.trans Finset.sdiff_subset)] at lower
  have present := Finset.mem_inter.mp (Finset.mem_sdiff.mp lower).1
  have notIsolated := (Finset.mem_sdiff.mp (inside present.1)).2
  have inV : a ∈ C.bandV := by
    by_contra outsideV
    exact notIsolated (Finset.mem_sdiff.mpr ⟨present.2, outsideV⟩)
  rw [Opt1Setup.bandV, definition1214LayerV, M.ud_mem_definition1214V C.hbond] at inV
  exact inV

/-- The original surviving lower-boundary component of a lower-partition
atom remains inside that same literal lower partition. -/
theorem q1215_actual_lower_component_subset
    {M : RawIncidence} (C : M.Opt1Setup) (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    {S : Finset M.Atom} (inside : S ⊆ C.band)
    {a : M.Atom} (atLower : a ∈ C.downPart S) (lower : a ∈ C.downSet S) :
    M.componentOfAtomIn (C.downPart S) ⟨a, atLower⟩ ⊆ C.downSet S := by
  rw [q1215_actual_downSet_eq C zetaOrdered middle inside, Finset.mem_sdiff] at lower
  intro b member
  obtain ⟨bLower, same⟩ := (M.mem_componentOfAtomIn (C.downPart S) ⟨a, atLower⟩ b).mp member
  rw [q1215_actual_downSet_eq C zetaOrdered middle inside, Finset.mem_sdiff]
  refine ⟨bLower, fun added => ?_⟩
  exact lower.2 (M.opt1_mem_fullOneBondPart_of_sameComponent C.hbond bLower atLower added
    (Relation.EqvGen.symm _ _ same))

end Boltzmann.HardSphere
