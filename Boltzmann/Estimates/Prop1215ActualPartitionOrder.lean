module

public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceCanonical

/-!
# Actual thin order for the literal terminal upper/lower partition

The partition's set identities and absence of reverse parent bonds need
only strict boundary order, Y inside the middle, and actual parent order.
They do not require the stronger segment-zone clauses of Opt1Geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The actual lower boundary and upper-or-Y target are disjoint. -/
theorem q1215_actual_lower_disjoint_target
    {M : RawIncidence} (C : M.Opt1Setup) (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU) :
    Disjoint (C.refinement.atomsAtThin C.zetaD) C.upTarget := by
  apply Finset.disjoint_left.mpr
  intro a lower target
  have layer := ((C.refinement.mem_atomsAtThin C.zetaD a).mp lower).2
  have strict : C.zetaD.Lt (C.refinement.thinLayer a) := by
    rcases Finset.mem_union.mp target with upper | inY
    · rw [((C.refinement.mem_atomsAtThin C.zetaU a).mp upper).2]
      exact zetaOrdered
    · exact ((C.refinement.mem_atomsThinIoo C.zetaD C.zetaU a).mp (middle inY)).2.1
  exact ThinLayer.lt_irrefl _ (layer ▸ strict)

/-- The literal lower partition is its surviving thin boundary minus the
actual full one-bond components added to the upper partition. -/
theorem q1215_actual_downSet_eq
    {M : RawIncidence} (C : M.Opt1Setup) (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    {S : Finset M.Atom} (inside : S ⊆ C.band) :
    C.downSet S = C.downPart S \ C.addedPart S := by
  ext a
  rw [Opt1Setup.downSet, udDownSet, Finset.mem_sdiff, Finset.mem_sdiff,
    Opt1Setup.downPart, Finset.mem_inter]
  constructor
  · rintro ⟨alive, notUpper⟩
    have notTarget : a ∉ C.upTarget := fun target =>
      notUpper (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨alive, target⟩))
    refine ⟨⟨alive, ?_⟩, fun added => notUpper (Finset.mem_union_right _ added)⟩
    rcases Finset.mem_union.mp (inside alive) with boundary | inY
    · rcases Finset.mem_union.mp boundary with upper | lower
      · exact False.elim (notTarget (Finset.mem_union_left _ upper))
      · exact lower
    · exact False.elim (notTarget (Finset.mem_union_right _ inY))
  · rintro ⟨⟨alive, lower⟩, notAdded⟩
    refine ⟨alive, ?_⟩
    rw [udUpSet, Finset.mem_union]
    rintro (target | added)
    · exact Finset.disjoint_left.mp (q1215_actual_lower_disjoint_target C zetaOrdered middle)
        lower (Finset.mem_inter.mp target).2
    · exact notAdded added

/-- Thin order and component closure exclude every parent bond from the
literal lower partition into the upper partition. -/
theorem q1215_actual_downSet_not_parent_upSet
    {M : RawIncidence} (C : M.Opt1Setup) (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    {S : Finset M.Atom} (inside : S ⊆ C.band) :
    ∀ d ∈ C.downSet S, ∀ u ∈ C.upSet S, ¬ M.Parent d u := by
  intro d lower u upper parent
  rw [q1215_actual_downSet_eq C zetaOrdered middle inside, Finset.mem_sdiff] at lower
  have atLower := (Finset.mem_inter.mp lower.1).2
  have layer := ((C.refinement.mem_atomsAtThin C.zetaD d).mp atLower).2
  rw [opt1_upSet_eq, Finset.mem_union] at upper
  rcases upper with target | added
  · have mono := ordered d u parent
    rw [layer] at mono
    rcases Finset.mem_union.mp (Finset.mem_inter.mp target).2 with atUpper | inY
    · rw [((C.refinement.mem_atomsAtThin C.zetaU u).mp atUpper).2] at mono
      exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le zetaOrdered mono)
    · have strict := ((C.refinement.mem_atomsThinIoo C.zetaD C.zetaU u).mp (middle inY)).2.1
      exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le strict mono)
  · exact lower.2 (M.opt1_fullOneBondPart_componentClosed C.hbond u added d lower.1 (Or.inr parent))

end Boltzmann.HardSphere
