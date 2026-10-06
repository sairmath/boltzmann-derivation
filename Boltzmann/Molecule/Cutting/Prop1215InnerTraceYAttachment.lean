module

public import Boltzmann.Molecule.Cutting.Prop1215InnerPrefixYInvariant
public import Boltzmann.Molecule.Cutting.Prop1215ThreeB
public import Boltzmann.Molecule.Cutting.Prop1218FullComponents

/-!
# Original Y attachments remain intact at the actual trace terminal

All of Y survives the exact inner traces without a fixed port, so it is
full in their terminal state. Every original bond incident to its original
components therefore retains its entire segment, including its upper
endpoint. This derives the current Y-attachment clause from the original
component attachment, without any current-survival input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

/-- Retaining full Y transports each original component attachment to
the current Y component with the same original bond intact. -/
theorem q1215_y_attachment_of_retained_full
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup) (S : Finset M.Atom) (keep : C.Ycomp ⊆ S)
    (fullY : M.r106IsFullIn S C.Ycomp)
    (attached : ∀ y (hy : y ∈ C.Ycomp),
      (M.udBondsBetween C.hbond (M.componentOfAtomIn C.Ycomp ⟨y, hy⟩)
        (C.refinement.atomsAtThin C.zetaU)).Nonempty) :
    M.tb15YAttachment C S := by
  have currentY : S ∩ C.Ycomp = C.Ycomp := Finset.inter_eq_right.mpr keep
  intro y member
  have inY := (Finset.mem_inter.mp member).2
  obtain ⟨e, bond⟩ := attached y inY
  have intact : M.SegmentIntact S e.1 := by
    have ends := M.r106_mem_segmentAtoms_of_parentVia (C.hbond.parentVia_endpoints e)
    have oriented := bond
    rw [M.ud_mem_udBondsBetween] at oriented
    rcases oriented with ⟨parent, _⟩ | ⟨_, child⟩
    · exact M.r106_segmentIntact_of_isFullIn path top bottom fullY
        ((M.mem_componentOfAtomIn C.Ycomp ⟨y, inY⟩ _).mp parent).1 ends.1
    · exact M.r106_segmentIntact_of_isFullIn path top bottom fullY
        ((M.mem_componentOfAtomIn C.Ycomp ⟨y, inY⟩ _).mp child).1 ends.2
  refine ⟨e, ?_⟩
  have current : e ∈ M.udIntactBondsBetween C.hbond S (M.componentOfAtomIn C.Ycomp ⟨y, inY⟩)
      (C.refinement.atomsAtThin C.zetaU) := by
    rw [M.ud_mem_udIntactBondsBetween]
    rw [M.ud_mem_udBondsBetween] at bond
    exact ⟨bond, intact⟩
  have component_congr (A B : Finset M.Atom) (equal : A = B) (ha : y ∈ A) (hb : y ∈ B) :
      M.componentOfAtomIn A ⟨y, ha⟩ = M.componentOfAtomIn B ⟨y, hb⟩ := by
    subst B
    rfl
  rw [component_congr _ _ currentY member inY]
  exact current

/-- The actual trace terminal derives its current Y attachment from
original component attachments and its proved retention/freedom of Y. -/
theorem q1215_inner_traces_Y_attachment
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) {C : M.Opt1Setup} (geometry : M.Opt1Geometry C)
    (attached : ∀ y (hy : y ∈ C.Ycomp),
      (M.udBondsBetween C.hbond (M.componentOfAtomIn C.Ycomp ⟨y, hy⟩)
        (C.refinement.atomsAtThin C.zetaU)).Nonempty)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T) :
    M.tb15YAttachment C T := by
  obtain ⟨_mono, freeY, keepY⟩ := q1215_option1_inner_traces_Y_invariants
    M path acyclic regular top bottom full C geometry first last
  apply q1215_y_attachment_of_retained_full path top bottom C T keepY ?_ attached
  intro a inY
  exact M.yfe_degreeIn_four top bottom freeY (Finset.mem_inter.mpr ⟨keepY inY, inY⟩)

end Boltzmann.Molecule.RawIncidence
