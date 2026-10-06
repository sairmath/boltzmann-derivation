module

public import Boltzmann.Estimates.Prop1215ActualBondThinGap
public import Boltzmann.Estimates.Prop1215ActualSpanningSegmentSweep
public import Boltzmann.Estimates.Prop1215ActualComponentBoundaryPrefix

/-!
# Original upper-to-lower bonds survive the actual boundary prefix

A direct upper-boundary bond avoids the middle by actual line order; a
Y-bond avoids unselected middle components by their actual closure. The
same boundary traces preserve both kinds of intact segments. The isolated
cut keeps their upper endpoint and thus their entire segment. Finally the
same cleanup's upper retention and port-form equality preserve that exact
original bond, without an Opt1Geometry or new surviving-bond assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Every original bond from the upper boundary or unchanged Y to the
lower boundary survives the actual two boundary traces and intervening cut. -/
theorem q1215_actual_boundary_upper_bond_survives
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (inMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (closed : ∀ a ∈ C.Ycomp, ∀ b ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
      M.BondAdjacent a b → b ∈ C.Ycomp)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
      (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
      (S \ C.isolated) closingCuts T)
    (e : M.BondEdge) (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.SegmentIntact T e.val := by
  have empty : C.refinement.deleted = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a removed
    have all : a ∈ C.refinement.atomsThinIcc C.zetaD C.zetaU := whole.symm ▸ Finset.mem_univ a
    exact ((C.refinement.mem_atomsThinIcc C.zetaD C.zetaU a).mp all).1 removed
  have parentSegment := tc15_parentAtom_mem_segmentAtoms C.hbond e
  have childSegment := tc15_childAtom_mem_segmentAtoms C.hbond e
  have outsideIntact : M.SegmentIntact (Finset.univ \ C.outside) e.val := by
    rcases Finset.mem_union.mp parent with high | y
    · exact q1215_spanning_bond_middle_cut_intact path C ordered e high child
    · intro a member
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro outside
      obtain ⟨middle, notY⟩ := Finset.mem_sdiff.mp outside
      exact notY (q1215_middle_components_segment_closed path C.refinement empty ordered
        (some C.zetaD) C.zetaU C.Ycomp inMiddle closed y parentSegment middle member)
  have sweepPreserves {A B : Finset M.Atom} {traceCuts : List M.Atom}
      (trace : M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) A traceCuts B)
      (noTop : M.NoCTopFixedEndIn A (A ∩ C.refinement.atomsAtThin C.zetaU))
      (noBottom : M.NoCBottomFixedEndIn A (A ∩ C.refinement.atomsAtThin C.zetaD))
      (intact : M.SegmentIntact A e.val) : M.SegmentIntact B e.val := by
    rcases Finset.mem_union.mp parent with high | y
    · exact q1215_boundary_sweep_preserves_spanning_segment path acyclic regular top bottom
        C.refinement ordered C.zetaD C.zetaU zetaOrdered whole trace high child
        parentSegment childSegment noTop noBottom intact
    · exact q1215_boundary_sweep_preserves_middle_segments path acyclic regular top bottom
        C.refinement ordered C.zetaD C.zetaU whole trace noTop noBottom
        (C.hbond.parentAtom e) (inMiddle y) e.val intact parentSegment
  obtain ⟨topEntry, bottomEntry⟩ := q1215_actual_boundary_middle_entry path full C ordered
  have firstIntact := sweepPreserves first topEntry bottomEntry outsideIntact
  obtain ⟨_firstRun, _firstStart, _firstEnd, _firstSteps, _firstTwo, firstTop, firstBottom⟩ :=
    q1215_actual_boundary_degreeTwo_replay path acyclic regular top bottom C.refinement
      ordered C.zetaD C.zetaU whole first topEntry bottomEntry
  have inBand : S ⊆ C.band :=
    first.remaining_subset.trans (q1215_after_middle_subset_option1_band M C whole)
  have keptParent : C.hbond.parentAtom e ∈ S \ C.isolated := by
    refine Finset.mem_sdiff.mpr ⟨firstIntact parentSegment, ?_⟩
    intro isolated
    have lower := ((C.refinement.mem_atomsAtThin C.zetaD _).mp (Finset.mem_sdiff.mp isolated).1).2
    rcases Finset.mem_union.mp parent with high | y
    · have upper := ((C.refinement.mem_atomsAtThin C.zetaU _).mp high).2
      exact ThinLayer.lt_irrefl _ ((lower.symm.trans upper) ▸ zetaOrdered)
    · have strict := ((C.refinement.mem_atomsThinIoo C.zetaD C.zetaU _).mp (inMiddle y)).2.1
      exact ThinLayer.lt_irrefl _ (lower ▸ strict)
  have isolatedIntact := q1215_actual_isolated_preserves_kept_segment path C S inBand
    keptParent firstIntact parentSegment
  obtain ⟨closingTop, closingBottom⟩ := q1215_actual_boundary_isolated_entry path C ordered
    zetaOrdered whole S firstTop firstBottom
  exact sweepPreserves last closingTop closingBottom isolatedIntact

/-- Upper retention and exact surviving port forms preserve the same
original upper-to-lower bond through the supplied actual cleanup. -/
theorem q1215_actual_boundary_upper_bond_cleanup_survives
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (inMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (closed : ∀ a ∈ C.Ycomp, ∀ b ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
      M.BondAdjacent a b → b ∈ C.Ycomp)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
      (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
      (S \ C.isolated) closingCuts T)
    (R : M.proposition1217Run) (keep : C.upSet T ⊆ R.remaining)
    (forms : ∀ p : M.Port, M.portAtom p ∈ R.remaining → M.portForm R.remaining p = M.portForm T p)
    (e : M.BondEdge) (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.SegmentIntact R.remaining e.val ∧ C.hbond.parentAtom e ∈ C.upSet T := by
  have intact := q1215_actual_boundary_upper_bond_survives path acyclic regular top bottom full
    C ordered zetaOrdered whole inMiddle closed first last e parent child
  have oldParent : C.hbond.parentAtom e ∈ C.upSet T := by
    rw [opt1_upSet_eq]
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨intact (tc15_parentAtom_mem_segmentAtoms C.hbond e), parent⟩)
  have oldPortIntact : M.SegmentIntact T (M.portEdge (C.hbond.portOnSide e .bottom)) := by
    simpa only [C.hbond.portEdge_portOnSide] using intact
  have oldForm : M.portForm T (C.hbond.portOnSide e .bottom) = .bond := by
    rw [M.portForm_of_intact oldPortIntact, C.hbond.portEdge_portOnSide]
    exact e.2
  have currentForm : M.portForm R.remaining (C.hbond.portOnSide e .bottom) = .bond :=
    (forms _ (keep oldParent)).trans oldForm
  refine ⟨?_, oldParent⟩
  have bond := (M.portForm_eq_bond_iff R.remaining (C.hbond.portOnSide e .bottom)).mp currentForm
  simpa only [C.hbond.portEdge_portOnSide] using bond.1

end Boltzmann.HardSphere
