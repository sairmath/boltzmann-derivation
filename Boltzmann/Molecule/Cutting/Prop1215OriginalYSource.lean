module

public import Boltzmann.Molecule.Cutting.Prop1215ThreeB
public import Boltzmann.Molecule.Cutting.Remark105
public import Boltzmann.Molecule.Cutting.Remark106
public import Boltzmann.Molecule.Cutting.Section122

/-!
# Original Y attachments from the actual selected particle lines

Definition 12.12 and Proposition 12.13 supply a particle line through each
selected Y component and through the same upper thin layer. The original
line traversal, with the existing Option 1 geometry, yields its first bond
from that component to the upper layer. This proves existence rather than
inferring it from footnote 15's uniqueness argument.

The literal selected-layer/Y identities and the existing source geometry
remain explicit. No original bond is identified with a replacement bond,
and no post-state attachment or survival premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2570_traversal_thin_le {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) {a : M.Atom}
    (member : a ∈ walk.atoms) :
    (C.refinement.thinLayer start).Le (C.refinement.thinLayer a) := by
  induction walk with
  | @finish incoming top atom serial =>
      have same : a = atom := by
        simpa only [LineTraversal.atoms, List.mem_singleton] using member
      subst a
      exact ThinLayer.le_refl _
  | @step incoming bond top child parent serial via rest ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ThinLayer.le_refl _
      · exact ThinLayer.le_trans (hgeom.parentThin parent child ⟨bond, via⟩)
          (ih member)

private theorem c2570_traversal_attachment {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) :
    ∀ hstart : start ∈ C.Ycomp, ∀ {target : M.Atom},
      target ∈ C.refinement.atomsAtThin C.zetaU → target ∈ walk.atoms →
      ∃ (e : M.BondEdge) (x : M.Atom) (hx : x ∈ C.Ycomp),
        M.SameBondComponentWithin C.Ycomp ⟨x, hx⟩ ⟨start, hstart⟩ ∧
          C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU ∧
            C.hbond.childAtom e = x := by
  induction walk with
  | @finish incoming top atom serial =>
      intro hstart target htarget member
      have same : target = atom := by
        simpa only [LineTraversal.atoms, List.mem_singleton] using member
      subst target
      exact False.elim ((M.opt1_ycomp_not_mem_thin C hgeom hstart).1 htarget)
  | @step incoming bond top child parent serial via rest ih =>
      intro hstart target htarget member
      rcases List.mem_cons.mp member with rfl | member
      · exact False.elim ((M.opt1_ycomp_not_mem_thin C hgeom hstart).1 htarget)
      · obtain ⟨_, p, _, _, _, hpatom, hpside, hpedge⟩ :=
          M.exists_ports_of_parentVia via
        have hpzone : M.portAtom p ∈ C.upZone := by
          rw [hpatom]
          exact M.yfe_mem_upZone C hstart
        have hparentSegment : parent ∈ M.segmentAtoms (M.portEdge p) := by
          rw [hpedge]
          exact (M.r106_mem_segmentAtoms_of_parentVia via).1
        have hparentZone := hgeom.topSegment p hpzone hpside hparentSegment
        rcases (Finset.mem_union.mp hparentZone) with hparentY | hparentBase
        · obtain ⟨e, x, hx, connected, upper, endpoint⟩ := ih hparentY htarget member
          have nextStep : M.SameBondComponentWithin C.Ycomp
              ⟨parent, hparentY⟩ ⟨child, hstart⟩ :=
            Relation.EqvGen.rel _ _ (Or.inl ⟨bond, via⟩)
          exact ⟨e, x, hx, Relation.EqvGen.trans _ _ _ connected nextStep, upper, endpoint⟩
        · refine ⟨⟨bond, via.1⟩, child, hstart, Relation.EqvGen.refl _, ?_, ?_⟩
          · simpa only [← C.hbond.eq_parentAtom_of_parentVia via] using hparentBase
          · exact (C.hbond.eq_childAtom_of_parentVia via).symm

private theorem c2570_sameLine_attachment
    (hpath : M.LinePathWellFormed) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {a b : M.Atom} {line : M.Line}
    (ha : a ∈ C.Ycomp) (hb : b ∈ C.refinement.atomsAtThin C.zetaU)
    (haLine : M.AtomOnLine a line) (hbLine : M.AtomOnLine b line) :
    ∃ (e : M.BondEdge) (x : M.Atom) (hx : x ∈ C.Ycomp),
      M.SameBondComponentWithin C.Ycomp ⟨x, hx⟩ ⟨a, ha⟩ ∧
        C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU ∧
          C.hbond.childAtom e = x := by
  obtain ⟨incoming, top, start, walk, owner, covers⟩ :=
    M.r105_exists_lineTraversal hpath haLine
  rcases LineTraversal.r105Split walk owner (covers a haLine) (covers b hbLine) with
    ⟨_, sub, _, bMember⟩ | ⟨_, sub, _, aMember⟩
  · exact c2570_traversal_attachment hgeom sub ha hb bMember
  · have wrong := c2570_traversal_thin_le hgeom sub aMember
    have hbLayer := (C.refinement.mem_atomsAtThin C.zetaU b).mp hb
    rw [hbLayer.2] at wrong
    have lower := (C.refinement.mem_atomsThinIoo C.zetaD C.zetaU a).mp
      (hgeom.ycomp_subset ha)
    exact False.elim
      (((ThinLayer.not_lt_iff_le _ _).mpr wrong) lower.2.2)

/-- Each component of the literal P12.13 Y has an original bond to the
literal upper layer chosen by Definition 12.12. The same existing geometry
and the actual selected particle-line witnesses produce the bond. -/
theorem q1215_originalYAttachment_of_selection
    (hpath : M.LinePathWellFormed) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212Upper C.layers C.hbond C.refinement gamma K)
    (upper : C.zetaU = sel.zetaU)
    (selectedY : C.Ycomp = proposition1213Y C.refinement C.hbond
      (C.layers.linesCrossingAt sel.layerBelow) sel.lineSet
      (some C.zetaD) sel.zetaU) :
    ∀ y : M.Atom, ∀ hy : y ∈ C.Ycomp,
      (M.udBondsBetween C.hbond (M.componentOfAtomIn C.Ycomp ⟨y, hy⟩)
        (C.refinement.atomsAtThin C.zetaU)).Nonempty := by
  classical
  intro y hy
  obtain ⟨component, eligible, hyComponent⟩ :=
    (M.b1213mem_proposition1213Y C.refinement C.hbond
      (C.layers.linesCrossingAt sel.layerBelow) sel.lineSet
      (some C.zetaD) sel.zetaU y).mp (selectedY ▸ hy)
  let middle := layerSelectionMiddle C.refinement (some C.zetaD) sel.zetaU
  have componentY : M.componentOfClass middle component ⊆ C.Ycomp := by
    intro x hx
    rw [selectedY, proposition1213Y]
    exact Finset.mem_biUnion.mpr
      ⟨component, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eligible⟩, hx⟩
  obtain ⟨line, lineSelected, uniqueLine⟩ := eligible.1
  have lineMeets : M.LineIntersectsAtomSet
      (M.componentOfClass middle component) line := by
    have lineMember : line ∈ (C.layers.linesCrossingAt sel.layerBelow).filter
        (fun q => M.LineIntersectsAtomSet (M.componentOfClass middle component) q) := by
      rw [uniqueLine]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp lineMember).2
  obtain ⟨a, haComponent, haLine⟩ := lineMeets
  have upperMeets : M.LineIntersectsAtomSet
      (C.refinement.atomsAtThin C.zetaU) line := by
    have filtered : line ∈ (layerSelectionAvoiding C.layers C.refinement
        sel.layerBelow sel.layerOne sel.thinIndex).filter (fun q =>
          M.LineIntersectsAtomSet
            (C.refinement.atomsAtThin (ThinLayer.mk sel.layerOne sel.thinIndex)) q) :=
      lineSelected
    rw [upper]
    exact (Finset.mem_filter.mp filtered).2
  obtain ⟨b, hb, hbLine⟩ := upperMeets
  have ha : a ∈ C.Ycomp := componentY haComponent
  have sameComponent : M.SameBondComponentWithin C.Ycomp ⟨a, ha⟩ ⟨y, hy⟩ :=
    M.lemma127_sameBondComponentWithin_mono componentY
      (M.lemma127_isConnectedIn_componentOfClass middle component
        ⟨a, haComponent⟩ ⟨y, hyComponent⟩)
  obtain ⟨e, x, hx, connected, parent, child⟩ :=
    c2570_sameLine_attachment hpath hgeom ha hb haLine hbLine
  refine ⟨e, (M.ud_mem_udBondsBetween C.hbond _ _ e).mpr (Or.inr ⟨parent, ?_⟩)⟩
  rw [child]
  exact (M.mem_componentOfAtomIn C.Ycomp ⟨y, hy⟩ x).mpr
    ⟨hx, Relation.EqvGen.trans _ _ _ connected sameComponent⟩

end Boltzmann.Molecule.RawIncidence
