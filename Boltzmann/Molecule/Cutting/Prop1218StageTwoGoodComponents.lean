module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionClosure

/-!
# Good marked components and their remote attachment segments

At one fixed cycle entry, `G` is the degree-three carrier in the whole
state `S`. Good and meeting components below are finite sets of quotient
classes of the existing restricted relation on `G`, not sets of atoms.
The actual two-mark region meets at most two such classes. Every remaining
good class has a marked representative joined to `A` by an intact original
maximal ov-segment. Choosing one such segment per remote class is injective:
two marked atoms on the same intact segment belong to the same old class.
This injection needs no forest assumption.

The source endpoint in `A` has old degree four, and in the dual algorithm
it is the ov-parent of the remote marked representative. These facts use
the actual lower no-bottom/no-two conditions and parent closure. Serial O
atoms on the chosen segment are retained in its full atom set; they are
not silently inserted into the old marked carrier. Distinct maximal
segments, rather than arbitrary edge representatives or particle lines,
are counted.

This supplies the remote count in Part 3 of Proposition 13.7, printed
page 158: at least the good-component count minus two. It asserts neither
an execution-dependent first contact nor a bound of two first contacts
per pair cut. Those require separate accounting on the actual trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Good classes of the old restricted marked-component quotient. -/
noncomputable def proposition1218StageTwoGoodComponents (M : RawIncidence)
    (S L A : Finset M.Atom) :
    Finset (M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)) := by
  classical
  exact (M.proposition1218StageTwoGoodSeed S L A).attach.image fun g =>
    M.proposition1218AtomOvComponent S (M.proposition1218StageTwoDegreeThree S L)
      ⟨g.1, ((p1218_mem_goodSeed S L A g.1).mp g.2).1⟩

/-- Old marked classes that actually meet the selected region. -/
noncomputable def proposition1218StageTwoMeetingComponents (M : RawIncidence)
    (S L A : Finset M.Atom) :
    Finset (M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)) := by
  classical
  exact (A ∩ M.proposition1218StageTwoDegreeThree S L).attach.image fun g =>
    M.proposition1218AtomOvComponent S (M.proposition1218StageTwoDegreeThree S L)
      ⟨g.1, (Finset.mem_inter.mp g.2).2⟩

/-- Good classes disjoint from the region's old marks. -/
noncomputable def proposition1218StageTwoRemoteComponents (M : RawIncidence)
    (S L A : Finset M.Atom) :
    Finset (M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)) := by
  classical
  exact M.proposition1218StageTwoGoodComponents S L A \
    M.proposition1218StageTwoMeetingComponents S L A

/-- A good quotient class has an actual old marked seed as representative. -/
theorem p1218_mem_goodComponents (S L A : Finset M.Atom)
    (c : M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)) :
    c ∈ M.proposition1218StageTwoGoodComponents S L A ↔
      ∃ g : M.AtomIn (M.proposition1218StageTwoDegreeThree S L),
        g.1 ∈ M.proposition1218StageTwoGoodSeed S L A ∧
          M.proposition1218AtomOvComponent S (M.proposition1218StageTwoDegreeThree S L) g = c := by
  classical
  constructor
  · intro member
    obtain ⟨g, _, equal⟩ := Finset.mem_image.mp member
    exact ⟨⟨g.1, ((p1218_mem_goodSeed S L A g.1).mp g.2).1⟩, g.2, equal⟩
  · rintro ⟨g, seed, equal⟩
    exact Finset.mem_image.mpr ⟨⟨g.1, seed⟩, Finset.mem_attach _ _, equal⟩

/-- A meeting quotient class contains an actual marked atom of `A`. -/
theorem p1218_mem_meetingComponents (S L A : Finset M.Atom)
    (c : M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)) :
    c ∈ M.proposition1218StageTwoMeetingComponents S L A ↔
      ∃ g : M.AtomIn (M.proposition1218StageTwoDegreeThree S L), g.1 ∈ A ∧
        M.proposition1218AtomOvComponent S (M.proposition1218StageTwoDegreeThree S L) g = c := by
  classical
  constructor
  · intro member
    obtain ⟨g, _, equal⟩ := Finset.mem_image.mp member
    exact ⟨⟨g.1, (Finset.mem_inter.mp g.2).2⟩, (Finset.mem_inter.mp g.2).1, equal⟩
  · rintro ⟨g, member, equal⟩
    exact Finset.mem_image.mpr
      ⟨⟨g.1, Finset.mem_inter.mpr ⟨member, g.2⟩⟩, Finset.mem_attach _ _, equal⟩

/-- These quotient classes are exactly the marked components in the
already defined good hull. This does not count its individual atoms. -/
theorem p1218_goodComponents_iff_goodHull {S L A : Finset M.Atom}
    (g : M.AtomIn (M.proposition1218StageTwoDegreeThree S L)) :
    M.proposition1218AtomOvComponent S (M.proposition1218StageTwoDegreeThree S L) g ∈
        M.proposition1218StageTwoGoodComponents S L A ↔
      g.1 ∈ M.proposition1218StageTwoGoodHull S L A := by
  constructor
  · intro member
    obtain ⟨h, seed, equal⟩ := (p1218_mem_goodComponents S L A _).mp member
    exact (p1218_mem_goodHull S L A g.1).mpr ⟨g.2, h, seed,
      (M.proposition1218_atomOvComponent_eq_iff S _ g h).mp equal.symm⟩
  · intro member
    obtain ⟨_, h, seed, same⟩ := (p1218_mem_goodHull S L A g.1).mp member
    exact (p1218_mem_goodComponents S L A _).mpr ⟨h, seed,
      ((M.proposition1218_atomOvComponent_eq_iff S _ g h).mpr same).symm⟩

/-- Meeting classes are good by their literal seed witnesses. -/
theorem p1218_meetingComponents_subset_good (S L A : Finset M.Atom) :
    M.proposition1218StageTwoMeetingComponents S L A ⊆
      M.proposition1218StageTwoGoodComponents S L A := by
  intro c member
  obtain ⟨g, inside, equal⟩ := (p1218_mem_meetingComponents S L A c).mp member
  exact (p1218_mem_goodComponents S L A c).mpr
    ⟨g, (p1218_mem_goodSeed S L A g.1).mpr ⟨g.2, Or.inl inside⟩, equal⟩

/-- At most one meeting class is charged to each old mark of `A`. -/
theorem p1218_meetingComponents_card_le (S L A : Finset M.Atom) :
    (M.proposition1218StageTwoMeetingComponents S L A).card ≤
      (A ∩ M.proposition1218StageTwoDegreeThree S L).card := by
  classical
  unfold proposition1218StageTwoMeetingComponents
  calc
    _ ≤ (A ∩ M.proposition1218StageTwoDegreeThree S L).attach.card := Finset.card_image_le
    _ = _ := Finset.card_attach

/-- The two-mark source region loses at most two classes when passing
from all good components to the remote ones. -/
theorem p1218_goodComponents_card_le_remote_add_two {S L A : Finset M.Atom}
    (twoMarks : (A ∩ M.proposition1218StageTwoDegreeThree S L).card = 2) :
    (M.proposition1218StageTwoGoodComponents S L A).card ≤
      (M.proposition1218StageTwoRemoteComponents S L A).card + 2 := by
  classical
  have bound := p1218_meetingComponents_card_le S L A
  have split := Finset.card_sdiff_add_card_eq_card
    (p1218_meetingComponents_subset_good S L A)
  change (M.proposition1218StageTwoRemoteComponents S L A).card + _ = _ at split
  omega

/-- No old marked representative of a remote class lies in `A`. -/
theorem p1218_remoteComponent_not_in_region {S L A : Finset M.Atom}
    {c : M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)}
    (remote : c ∈ M.proposition1218StageTwoRemoteComponents S L A)
    {g : M.AtomIn (M.proposition1218StageTwoDegreeThree S L)}
    (equal : M.proposition1218AtomOvComponent S
      (M.proposition1218StageTwoDegreeThree S L) g = c) : g.1 ∉ A := by
  classical
  intro member
  exact (Finset.mem_sdiff.mp remote).2
    ((p1218_mem_meetingComponents S L A c).mpr ⟨g, member, equal⟩)

/-- Explicit geometric data attached to one old marked quotient class.
The whole original segment is recorded, including serial O atoms not in G. -/
structure proposition1218StageTwoRemoteAttachment (M : RawIncidence)
    (S L A : Finset M.Atom)
    (component : M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)) where
  mark : M.AtomIn (M.proposition1218StageTwoDegreeThree S L)
  regionAtom : M.Atom
  edge : M.Edge
  class_eq : M.proposition1218AtomOvComponent S
    (M.proposition1218StageTwoDegreeThree S L) mark = component
  mark_outside : mark.1 ∉ A
  region_mem : regionAtom ∈ A
  adjacent : M.proposition1218OvAdjacentIn S mark.1 regionAtom
  intact : M.SegmentIntact S edge
  mark_mem_segment : mark.1 ∈ M.segmentAtoms edge
  region_mem_segment : regionAtom ∈ M.segmentAtoms edge

/-- Every remote class produces its own real old attachment witness. -/
theorem p1218_remoteAttachment_exists {S L A : Finset M.Atom}
    {c : M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)}
    (remote : c ∈ M.proposition1218StageTwoRemoteComponents S L A) :
    Nonempty (M.proposition1218StageTwoRemoteAttachment S L A c) := by
  classical
  obtain ⟨g, seed, equal⟩ := (p1218_mem_goodComponents S L A c).mp
    (Finset.mem_sdiff.mp remote).1
  have outside := p1218_remoteComponent_not_in_region remote equal
  have attachment := ((p1218_mem_goodSeed S L A g.1).mp seed).2.resolve_left outside
  obtain ⟨a, member, adjacent⟩ := attachment
  obtain ⟨e, intact, markSegment, regionSegment⟩ := p1218_boundary_ovAdjacent_segment adjacent
  exact ⟨⟨g, a, e, equal, outside, member, adjacent, intact, markSegment, regionSegment⟩⟩

/-- A fixed witness is chosen internally for each finite remote class. -/
noncomputable def proposition1218StageTwoRemoteChoice (M : RawIncidence)
    (S L A : Finset M.Atom)
    (c : ↥(M.proposition1218StageTwoRemoteComponents S L A)) :
    M.proposition1218StageTwoRemoteAttachment S L A c.1 :=
  Classical.choice (p1218_remoteAttachment_exists c.2)

/-- The canonical maximal segment of the chosen attachment, not its
arbitrary edge representative and not its entire particle line. -/
noncomputable def proposition1218StageTwoRemoteSegment (M : RawIncidence)
    (S L A : Finset M.Atom)
    (c : ↥(M.proposition1218StageTwoRemoteComponents S L A)) : M.MaximalOvSegment :=
  M.maximalOvSegmentOf (M.proposition1218StageTwoRemoteChoice S L A c).edge

/-- The finite collection of selected distinct remote attachment segments. -/
noncomputable def proposition1218StageTwoRemoteSegments (M : RawIncidence)
    (S L A : Finset M.Atom) : Finset M.MaximalOvSegment := by
  classical
  exact Finset.univ.image (M.proposition1218StageTwoRemoteSegment S L A)

/-- Any old marked atoms on the same intact segment have the same old
restricted component. Intermediate O atoms are not required to be marked. -/
theorem p1218_marked_same_segment_same_component
    (hpath : M.LinePathWellFormed) {S L : Finset M.Atom}
    (g h : M.AtomIn (M.proposition1218StageTwoDegreeThree S L))
    {e : M.Edge} (intact : M.SegmentIntact S e)
    (hg : g.1 ∈ M.segmentAtoms e) (hh : h.1 ∈ M.segmentAtoms e) :
    M.proposition1218AtomOvComponent S (M.proposition1218StageTwoDegreeThree S L) g =
      M.proposition1218AtomOvComponent S (M.proposition1218StageTwoDegreeThree S L) h := by
  classical
  by_cases equal : g.1 = h.1
  · exact congrArg (M.proposition1218AtomOvComponent S _) (Subtype.ext equal)
  · apply (M.proposition1218_atomOvComponent_eq_iff S _ g h).mpr
    exact Relation.EqvGen.rel _ _
      (M.ovParentIn_or_of_common_segment hpath intact hg hh equal)

/-- A remote attachment segment contains no old marked atom of `A`. -/
theorem p1218_remoteAttachment_no_region_mark
    (hpath : M.LinePathWellFormed) {S L A : Finset M.Atom}
    {c : M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)}
    (remote : c ∈ M.proposition1218StageTwoRemoteComponents S L A)
    (data : M.proposition1218StageTwoRemoteAttachment S L A c)
    {a : M.Atom} (marked : a ∈ A ∩ M.proposition1218StageTwoDegreeThree S L) :
    a ∉ M.segmentAtoms data.edge := by
  intro onSegment
  let g : M.AtomIn (M.proposition1218StageTwoDegreeThree S L) :=
    ⟨a, (Finset.mem_inter.mp marked).2⟩
  have same := p1218_marked_same_segment_same_component hpath data.mark g
    data.intact data.mark_mem_segment onSegment
  exact p1218_remoteComponent_not_in_region remote
    (same.symm.trans data.class_eq) (Finset.mem_inter.mp marked).1

/-- Distinct remote quotient classes choose distinct canonical segments.
The proof uses only line-path geometry, not a forest or a pair-count bound. -/
theorem p1218_remoteSegment_injective (hpath : M.LinePathWellFormed)
    (S L A : Finset M.Atom) :
    Function.Injective (M.proposition1218StageTwoRemoteSegment S L A) := by
  intro c d equal
  let left := M.proposition1218StageTwoRemoteChoice S L A c
  let right := M.proposition1218StageTwoRemoteChoice S L A d
  have sameSegment : M.SameMaximalOvSegment left.edge right.edge :=
    (p1218_boundary_segmentOf_eq left.edge right.edge).mp equal
  have rightOnLeft : right.mark.1 ∈ M.segmentAtoms left.edge := by
    rw [M.segmentAtoms_congr sameSegment]
    exact right.mark_mem_segment
  have sameClass := p1218_marked_same_segment_same_component hpath left.mark right.mark
    left.intact left.mark_mem_segment rightOnLeft
  exact Subtype.ext (left.class_eq.symm.trans (sameClass.trans right.class_eq))

/-- There is one distinct selected maximal segment for every remote class. -/
theorem p1218_remoteSegments_card (hpath : M.LinePathWellFormed)
    (S L A : Finset M.Atom) :
    (M.proposition1218StageTwoRemoteSegments S L A).card =
      (M.proposition1218StageTwoRemoteComponents S L A).card := by
  classical
  unfold proposition1218StageTwoRemoteSegments
  rw [Finset.card_image_of_injective _ (p1218_remoteSegment_injective hpath S L A)]
  simp

/-- The safe natural-number form of the source's remote-segment lower
bound: the two classes meeting A remain explicit exceptions. -/
theorem p1218_goodComponents_card_le_remoteSegments_add_two
    (hpath : M.LinePathWellFormed) {S L A : Finset M.Atom}
    (twoMarks : (A ∩ M.proposition1218StageTwoDegreeThree S L).card = 2) :
    (M.proposition1218StageTwoGoodComponents S L A).card ≤
      (M.proposition1218StageTwoRemoteSegments S L A).card + 2 := by
  rw [p1218_remoteSegments_card hpath S L A]
  exact p1218_goodComponents_card_le_remote_add_two twoMarks

/-- Every actual A atom on a remote attachment segment has old degree
four under the source degree conditions, even when it is an intermediate O. -/
theorem p1218_remoteAttachment_region_degree_four
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S L A : Finset M.Atom} (hLS : L ⊆ S) (hAL : A ⊆ L)
    (noBottom : M.NoCBottomFixedEndIn S L)
    (ready : ∀ a ∈ L, M.degreeIn S a ≠ 2)
    {c : M.proposition1218OvComponent S (M.proposition1218StageTwoDegreeThree S L)}
    (remote : c ∈ M.proposition1218StageTwoRemoteComponents S L A)
    (data : M.proposition1218StageTwoRemoteAttachment S L A c)
    {a : M.Atom} (ha : a ∈ A) (onSegment : a ∈ M.segmentAtoms data.edge) :
    M.degreeIn S a = 4 := by
  classical
  have lower := hAL ha
  have minimum := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
    (hLS lower) lower noBottom
  have notTwo := ready a lower
  have notThree : M.degreeIn S a ≠ 3 := by
    intro three
    exact p1218_remoteAttachment_no_region_mark hpath remote data
      (Finset.mem_inter.mpr ⟨ha, (p1218_mem_stageTwoDegreeThree S L a).mpr ⟨lower, three⟩⟩)
      onSegment
  have maximum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  omega

/-- In the dual source region a lower ov-parent of an A atom stays in A.
The actual serial path includes every intervening lower O atom. -/
theorem p1218_region_closed_under_ovParent
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {A : Finset M.Atom} (region : M.proposition1218StageTwoTwoMarkRegion U A)
    {a m : M.Atom} (ha : a ∈ A) (hm : m ∈ U.lower)
    (parent : M.OvParentIn U.state m a) : m ∈ A := by
  obtain ⟨_, path⟩ := p1218_liveUp_of_ovParentIn hpath hno hm parent
  exact p1218_liveFocus_subset_region region ha
    (Finset.mem_filter.mpr ⟨hm, path.to_reflTransGen⟩)

/-- The chosen attachment points down from A to the remote marked atom.
This is the dual of the ov-parent direction printed in Proposition 13.7. -/
theorem p1218_remoteChoice_parent
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {A : Finset M.Atom} (region : M.proposition1218StageTwoTwoMarkRegion U A)
    (c : ↥(M.proposition1218StageTwoRemoteComponents U.state U.lower A)) :
    M.OvParentIn U.state
      (M.proposition1218StageTwoRemoteChoice U.state U.lower A c).regionAtom
      (M.proposition1218StageTwoRemoteChoice U.state U.lower A c).mark.1 := by
  let data := M.proposition1218StageTwoRemoteChoice U.state U.lower A c
  rcases data.adjacent with reverse | forward
  · exact False.elim (data.mark_outside (p1218_region_closed_under_ovParent
      hpath hno region data.region_mem
      (p1218_stageTwoDegreeThree_subset U.state U.lower data.mark.2) reverse))
  · exact forward

/-- The actual initial selection and its no-two entry condition give the
old degree-four attachment endpoint internally, without current canonicality. -/
theorem p1218_remoteChoice_source_degree_four
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {A : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    (c : ↥(M.proposition1218StageTwoRemoteComponents U.state U.lower A)) :
    M.degreeIn U.state
      (M.proposition1218StageTwoRemoteChoice U.state U.lower A c).regionAtom = 4 := by
  let data := M.proposition1218StageTwoRemoteChoice U.state U.lower A c
  have lower : A ⊆ U.lower := selection.region.subsetLarge.trans
    (p1218_componentHull_subset U.state U.lower _)
  exact p1218_remoteAttachment_region_degree_four hpath hacyclic hreg htop hbottom
    (proposition1217_lower_subset_state U) lower
    (p1218_nextAnchor_noBottom htop hbottom (p1218_nextAnchor_of_initialSelection selection))
    ready c.2 data data.region_mem data.region_mem_segment

end Boltzmann.Molecule.RawIncidence
