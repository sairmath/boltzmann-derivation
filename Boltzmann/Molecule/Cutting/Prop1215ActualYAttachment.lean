module

public import Boltzmann.Molecule.Cutting.Prop1215ThreeB
public import Boltzmann.Molecule.Cutting.Remark106

/-!
# Original Y attachments survive the same Option 1 run

Proposition 12.15(3), printed page 148 and footnote 15: Y remains whole
and carries no fixed end. For any original bond from a component of Y to
the original upper layer, breaking its maximal segment would create a
fixed port at its Y endpoint. The original bond therefore remains intact.
Since state intersect Y equals Y, its original component is the exact
component required by tb15YAttachment in that state.

The actual-run theorem derives both preservation facts from the existing
Option 1 producer and original fullness/geometry. The original component-
to-base bond existence remains an explicit internal source premise, not
a post-state attachment or survival certificate. Nothing identifies the
refinement survivors with the original whole atom set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The same original Y-to-base bond is intact when Y is preserved and has
no fixed port. Its component is unchanged because all of Y survives. -/
theorem q1215_yAttachment_of_original
    (hpath : M.LinePathWellFormed) {C : M.Opt1Setup} {state : Finset M.Atom}
    (keep : C.Ycomp ⊆ state)
    (nofixed : M.yfeNoFixedEndIn state (state ∩ C.Ycomp))
    (original : ∀ y : M.Atom, ∀ hy : y ∈ C.Ycomp,
      (M.udBondsBetween C.hbond (M.componentOfAtomIn C.Ycomp ⟨y, hy⟩)
        (C.refinement.atomsAtThin C.zetaU)).Nonempty) :
    M.tb15YAttachment C state := by
  classical
  have same : state ∩ C.Ycomp = C.Ycomp := Finset.inter_eq_right.mpr keep
  have clean : M.yfeNoFixedEndIn state C.Ycomp := by
    simpa only [same] using nofixed
  unfold tb15YAttachment
  rw [same]
  intro y hy
  obtain ⟨e, member⟩ := original y hy
  have endpoints := (M.ud_mem_udBondsBetween C.hbond _ _ e).mp member
  refine ⟨e, (M.ud_mem_udIntactBondsBetween C.hbond state _ _ e).mpr
    ⟨endpoints, ?_⟩⟩
  have touches : ∃ x ∈ C.Ycomp, x ∈ M.segmentAtoms e.1 := by
    rcases endpoints with ⟨parent, _⟩ | ⟨_, child⟩
    · exact ⟨C.hbond.parentAtom e,
        M.componentOfAtomIn_subset C.Ycomp ⟨y, hy⟩ parent,
        M.bcb_parentAtom_mem_segmentAtoms C.hbond e⟩
    · exact ⟨C.hbond.childAtom e,
        M.componentOfAtomIn_subset C.Ycomp ⟨y, hy⟩ child,
        M.bcb_childAtom_mem_segmentAtoms C.hbond e⟩
  by_contra broken
  obtain ⟨x, hx, onSegment⟩ := touches
  obtain ⟨p, fixed⟩ :=
    M.r106_fixedPortsIn_nonempty_of_segment_broken hpath broken onSegment
  obtain ⟨atX, form⟩ := (M.mem_fixedPortsIn state x p).mp fixed
  exact clean p (atX.symm ▸ hx) form

/-- On the same actual execution, original fullness supplies the initial
no-fixed-end data, and the existing preservation theorems supply all
post-state information needed for the surviving attachment. -/
theorem q1215_yAttachment_of_reaches
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {fin : Opt1State M}
    (reaches : M.Opt1Reaches C (opt1Start C) fin)
    (original : ∀ y : M.Atom, ∀ hy : y ∈ C.Ycomp,
      (M.udBondsBetween C.hbond (M.componentOfAtomIn C.Ycomp ⟨y, hy⟩)
        (C.refinement.atomsAtThin C.zetaU)).Nonempty) :
    M.tb15YAttachment C fin.remaining := by
  have initialMono : M.Opt1MonoInvariant C (opt1Start C) :=
    ⟨M.yfe_noCTopFixedEndIn_start hfull hgeom,
      M.yfe_noCBottomFixedEndIn_start hfull hgeom⟩
  have initialFree := M.yfe_noFixedEndIn_start hfull hgeom
  have kept := M.yfe_ycomp_subset_of_reaches hpath hacyclic hreg htop hbottom
    hgeom reaches initialMono initialFree
  have nofixed := M.yfe_noFixedEndIn_of_reaches hpath hacyclic hreg htop hbottom
    hgeom reaches initialMono initialFree
  apply q1215_yAttachment_of_original hpath ?_ nofixed original
  intro y hy
  exact kept (Finset.mem_inter.mpr ⟨yfe_ycomp_subset_survivors hgeom hy, hy⟩)

/-- The original terminal-state producer returns an actually attached Y
on its same chosen execution. Its original source contract is retained. -/
theorem q1215_exists_terminal_yAttachment
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (original : ∀ y : M.Atom, ∀ hy : y ∈ C.Ycomp,
      (M.udBondsBetween C.hbond (M.componentOfAtomIn C.Ycomp ⟨y, hy⟩)
        (C.refinement.atomsAtThin C.zetaU)).Nonempty) :
    ∃ fin : Opt1State M, M.Opt1Reaches C (opt1Start C) fin ∧
      fin.stage = .finished ∧ M.Opt1Invariant C fin ∧
      M.Opt1MonoInvariant C fin ∧
      C.refinement.survivors ∩ C.Ycomp ⊆ fin.remaining ∧
      M.yfeNoFixedEndIn fin.remaining (fin.remaining ∩ C.Ycomp) ∧
      M.tb15YAttachment C fin.remaining := by
  obtain ⟨fin, reaches, terminal, invariant, mono, kept, nofixed⟩ :=
    M.yfe_exists_terminal_state_of_isFull hpath hacyclic hreg htop hbottom hfull hgeom
  refine ⟨fin, reaches, terminal, invariant, mono, kept, nofixed, ?_⟩
  apply q1215_yAttachment_of_original hpath ?_ nofixed original
  intro y hy
  exact kept (Finset.mem_inter.mpr ⟨yfe_ycomp_subset_survivors hgeom hy, hy⟩)

end Boltzmann.Molecule.RawIncidence
