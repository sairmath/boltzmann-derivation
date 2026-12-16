module

public import Boltzmann.Estimates.Prop1215ActualPartitionOrder

/-!
# Canonical terminal partition from actual thin geometry and source forests

The literal Y and upper boundary are merged using their original unique
attachment. The added lower components have unique attachment from their
actual full-one-bond definition. Actual thin order, the proved endpoint
guards and terminal degrees supply all other canonical clauses. None of
these implications requires the segment-zone fields of Opt1Geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The literal upper partition is a forest by the two genuine unique
attachments and the three source forests, with only actual thin separation. -/
theorem q1215_actual_upper_partition_forest
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup) (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (S : Finset M.Atom)
    (forestUpper : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (forestLower : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (forestY : M.IsForestIn C.hbond C.Ycomp)
    (attachedY : M.ForestUnionUniqueAttachment C.hbond C.Ycomp (C.refinement.atomsAtThin C.zetaU)) :
    M.IsForestIn C.hbond (C.upSet S) := by
  have apart : Disjoint C.Ycomp (C.refinement.atomsAtThin C.zetaU) := by
    apply Finset.disjoint_left.mpr
    intro a selected upper
    have strict := ((C.refinement.mem_atomsThinIoo C.zetaD C.zetaU a).mp (middle selected)).2.2
    have layer := ((C.refinement.mem_atomsAtThin C.zetaU a).mp upper).2
    exact ThinLayer.lt_irrefl _ (layer ▸ strict)
  have currentY := q1215_unique_attachment_restrict C.hbond apart attachedY
    (show S ∩ C.Ycomp ⊆ C.Ycomp from Finset.inter_subset_right)
    (show S ∩ C.refinement.atomsAtThin C.zetaU ⊆ C.refinement.atomsAtThin C.zetaU
      from Finset.inter_subset_right)
  have targetForest : M.IsForestIn C.hbond (S ∩ C.upTarget) := by
    rw [Opt1Setup.upTarget, Finset.inter_union_distrib_left, Finset.union_comm]
    exact M.forestUnion_isForestIn C.hbond
      (apart.mono Finset.inter_subset_right Finset.inter_subset_right)
      (M.opt1_isForestIn_of_subset C.hbond Finset.inter_subset_right forestY)
      (M.opt1_isForestIn_of_subset C.hbond Finset.inter_subset_right forestUpper) currentY
  have lowerApart : Disjoint (C.downPart S) C.upTarget :=
    (q1215_actual_lower_disjoint_target C zetaOrdered middle).mono Finset.inter_subset_right
      (Finset.Subset.refl _)
  have addedSubset : C.addedPart S ⊆ C.downPart S :=
    M.ud_udFullOneBondPart_subset C.hbond _ _ _
  have addedForest : M.IsForestIn C.hbond (C.addedPart S) :=
    M.opt1_isForestIn_of_subset C.hbond (addedSubset.trans Finset.inter_subset_right) forestLower
  have addedApart : Disjoint (C.addedPart S) (S ∩ C.upTarget) :=
    lowerApart.mono addedSubset Finset.inter_subset_right
  have addedUnique := q1215_full_one_bond_unique_attachment path top bottom C.hbond S
    (C.downPart S) C.upTarget lowerApart
  rw [opt1_upSet_eq, Finset.union_comm]
  exact M.forestUnion_isForestIn C.hbond addedApart addedForest targetForest addedUnique

/-- Source forests/attachment and the actual terminal invariants imply
canonical UD on the literal partition, without a segment-zone certificate. -/
theorem q1215_actual_partition_canonical
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup) (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (S : Finset M.Atom) (inside : S ⊆ C.band)
    (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (noTop : M.NoCTopFixedEndIn S (S ∩ C.upZone))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ C.refinement.atomsAtThin C.zetaD))
    (forestUpper : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (forestLower : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (forestY : M.IsForestIn C.hbond C.Ycomp)
    (attachedY : M.ForestUnionUniqueAttachment C.hbond C.Ycomp (C.refinement.atomsAtThin C.zetaU)) :
    M.proposition1217IsCanonicalUD C.hbond (q1215_option1_terminal_partition C S) := by
  have lowerSubset : C.downSet S ⊆ S ∩ C.refinement.atomsAtThin C.zetaD := by
    rw [q1215_actual_downSet_eq C zetaOrdered middle inside]
    exact Finset.sdiff_subset
  dsimp only [proposition1217IsCanonicalUD, proposition1217IsUDMolecule,
    q1215_option1_terminal_partition]
  refine ⟨⟨q1215_actual_upper_partition_forest path top bottom C zetaOrdered middle S
    forestUpper forestLower forestY attachedY,
    M.opt1_isForestIn_of_subset C.hbond (lowerSubset.trans Finset.inter_subset_right) forestLower,
    ?_, ?_, q1215_actual_downSet_not_parent_upSet C zetaOrdered middle ordered inside⟩,
    M.opt1_upSet_noCTopFixedEnd top bottom noTop, ?_⟩
  · intro a upper
    exact terminal a (M.ud_udUpSet_subset C.hbond C.refinement C.zetaD C.zetaU C.Ycomp S upper)
  · intro a lower
    exact terminal a (Finset.mem_inter.mp (lowerSubset lower)).1
  · exact noBottom.mono lowerSubset

end Boltzmann.HardSphere
