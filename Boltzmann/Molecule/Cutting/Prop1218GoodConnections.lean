module

public import Boltzmann.Molecule.Cutting.Prop1218FullComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageBounds

/-!
# Section 13.5: an unbroken good UD connection stays good

Source: arXiv:2408.07818v3, printed page 167, Stages 1 and 3, together with
Explanation.pdf, item 2.  The proof uses the actual surviving layers, with
degree measured in the whole surviving state.  If the new lower component
of a retained connection is not full, the local lower-degree condition
provides a degree-three atom.  If that component is full, the full-component
preservation theorem identifies it with its old component.  A previous
degree-three witness is then impossible, and a previous second connection
survives on its intact maximal ov-segment.

The inherited `proposition1217SameLowerComponent` predicate uses ambient
`SameBondComponentWithin` on the lower carrier.  In the nonfull branch the
degree-three witness therefore lies in this stored ambient component;
post-cut adjacency or reachability to that witness is not proved here.
In the full branch every incident segment is intact, as proved in
`Remark106`.  A bridge to components defined using surviving bonds is still
needed before interpreting the general result as retention for physical
post-cut components.  The existing predicates are not changed.

The generic retention result takes a degree condition on the surviving lower
layer.  For canonical UD states that condition is proved from their fixed-end
conditions and absence of degree-two atoms.  The actual cutting algorithms,
preservation of the required local state conditions and the bounds charging
broken connections to cut atoms remain separate obligations.  This file
proves retention and its finite-set count; it does not prove Proposition
12.18 or remove a consumer's `hobl`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Both ends of the oriented bond lie on its maximal ov-segment. -/
theorem p1218_endpoints_mem_segmentAtoms {e : M.Edge} {a b : M.Atom}
    (h : M.ParentVia e a b ∨ M.ParentVia e b a) :
    a ∈ M.segmentAtoms e ∧ b ∈ M.segmentAtoms e := by
  rcases h with h | h
  · exact M.r106_mem_segmentAtoms_of_parentVia h
  · exact (M.r106_mem_segmentAtoms_of_parentVia h).symm

/-- The named lower endpoint of a connection lies on its maximal
ov-segment; this does not require that the segment still be intact. -/
theorem p1218_lowerEndpoint_mem_segmentAtoms {U : M.proposition1217UD}
    {e : M.Edge} {b : M.Atom} (h : M.proposition1217LowerEndpoint U e b) :
    b ∈ M.segmentAtoms e := by
  obtain ⟨_, a, _, hends⟩ := h
  exact (p1218_endpoints_mem_segmentAtoms hends).2

/-- An intact segment keeps its two endpoints in the restricted layers. -/
theorem p1218_lowerEndpoint_of_intact_cut
    {before after : M.proposition1217UD}
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state)
    {e : M.Edge} {b : M.Atom}
    (h : M.proposition1217LowerEndpoint before e b)
    (hintact : M.SegmentIntact after.state e) :
    M.proposition1217LowerEndpoint after e b := by
  obtain ⟨hb, a, ha, hends⟩ := h
  obtain ⟨haseg, hbseg⟩ := p1218_endpoints_mem_segmentAtoms hends
  refine ⟨?_, a, ?_, hends⟩
  · rw [hlower]
    exact Finset.mem_inter.mpr ⟨hb, hintact hbseg⟩
  · rw [hupper]
    exact Finset.mem_inter.mpr ⟨ha, hintact haseg⟩

/-- The actual UD-connection predicate survives when its segment does. -/
theorem p1218_udConnection_of_intact_cut
    {before after : M.proposition1217UD}
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state)
    {e : M.Edge} (h : M.proposition1217IsUDConnection before e)
    (hintact : M.SegmentIntact after.state e) :
    M.proposition1217IsUDConnection after e := by
  obtain ⟨_, a, ha, b, hb, hends⟩ := h
  have hendpoint : M.proposition1217LowerEndpoint before e b :=
    ⟨hb, a, ha, hends⟩
  obtain ⟨hb', a', ha', hends'⟩ :=
    p1218_lowerEndpoint_of_intact_cut hupper hlower hendpoint hintact
  exact ⟨hintact, a', ha', b, hb', hends'⟩

/-- The inherited ambient lower-component relation agrees with membership
in the component of its second endpoint on the same lower-layer carrier. -/
theorem p1218_sameLowerComponent_iff_mem {U : M.proposition1217UD}
    {a b : M.Atom} (hb : b ∈ U.lower) :
    M.proposition1217SameLowerComponent U a b ↔
      a ∈ M.componentOfAtomIn U.lower ⟨b, hb⟩ := by
  constructor
  · rintro ⟨ha, _, hsame⟩
    exact (M.mem_componentOfAtomIn U.lower ⟨b, hb⟩ a).mpr ⟨ha, hsame⟩
  · intro h
    obtain ⟨ha, hsame⟩ := (M.mem_componentOfAtomIn U.lower ⟨b, hb⟩ a).mp h
    exact ⟨ha, hb, hsame⟩

/-- A nonfull lower component has a degree-three atom once all surviving
lower atoms have degree at least three. -/
theorem p1218_nonfull_lowerComponent_degreeThree
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (hdegree : ∀ a ∈ U.lower, 3 ≤ M.degreeIn U.state a)
    {b : M.Atom} (hb : b ∈ U.lower)
    (hnotfull : ¬ M.r106IsFullIn U.state (M.componentOfAtomIn U.lower ⟨b, hb⟩)) :
    ∃ a : M.Atom, M.proposition1217SameLowerComponent U a b ∧
      M.degreeIn U.state a = 3 := by
  classical
  unfold r106IsFullIn at hnotfull
  push Not at hnotfull
  obtain ⟨a, ha, hne⟩ := hnotfull
  have haLower : a ∈ U.lower := M.componentOfAtomIn_subset U.lower ⟨b, hb⟩ ha
  have hthree := hdegree a haLower
  have hfour := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state a
  exact ⟨a, (p1218_sameLowerComponent_iff_mem hb).mpr ha, by omega⟩

/-- If the new lower component is full, every atom in the old lower
component still belongs to this same component after restriction. -/
theorem p1218_sameLowerComponent_of_full_cut
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {before after : M.proposition1217UD}
    (hlower : after.lower = before.lower ∩ after.state)
    {a b : M.Atom} (hb : b ∈ after.lower)
    (hfull : M.r106IsFullIn after.state (M.componentOfAtomIn after.lower ⟨b, hb⟩))
    (hsame : M.proposition1217SameLowerComponent before a b) :
    M.proposition1217SameLowerComponent after a b := by
  have hbOld : b ∈ before.lower := (Finset.mem_inter.mp (hlower ▸ hb)).1
  have hcomponent := p1218_full_layer_component_eq hpath htop hbottom hlower hfull
  have haOld : a ∈ M.componentOfAtomIn before.lower ⟨b, hbOld⟩ :=
    (p1218_sameLowerComponent_iff_mem hbOld).mp hsame
  apply (p1218_sameLowerComponent_iff_mem hb).mpr
  rw [← hcomponent]
  exact haOld

/-- Retention in the existing good-UD predicate for the restrictions in
Stages 1 and 3.  The lower-component relation retains its inherited ambient
meaning; the hypotheses specify the restricted layers and local degrees. -/
theorem proposition1218_goodUDConnection_of_intact_cut
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {before after : M.proposition1217UD}
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state)
    (hdegree : ∀ a ∈ after.lower, 3 ≤ M.degreeIn after.state a)
    {e : M.Edge} (hgood : M.proposition1217IsGoodUDConnection before e)
    (hintact : M.SegmentIntact after.state e) :
    M.proposition1217IsGoodUDConnection after e := by
  classical
  have hconnection := p1218_udConnection_of_intact_cut hupper hlower hgood.1 hintact
  obtain ⟨b, hendpoint, hreason⟩ : ∃ b : M.Atom,
      M.proposition1217LowerEndpoint before e b ∧
        ((∃ e' : M.Edge, e' ≠ e ∧ M.proposition1217IsUDConnection before e' ∧
            ∃ b' : M.Atom, M.proposition1217LowerEndpoint before e' b' ∧
              M.proposition1217SameLowerComponent before b b') ∨
          ∃ a : M.Atom, M.proposition1217SameLowerComponent before a b ∧
            M.degreeIn before.state a = 3) := by
    rcases hgood.2 with hpair | hthree
    · obtain ⟨e', hne, he', b, b', hb, hb', hsame⟩ := hpair
      exact ⟨b, hb, Or.inl ⟨e', hne, he', b', hb', hsame⟩⟩
    · obtain ⟨b, hb, a, hsame, hthree⟩ := hthree
      exact ⟨b, hb, Or.inr ⟨a, hsame, hthree⟩⟩
  have hendpointAfter := p1218_lowerEndpoint_of_intact_cut hupper hlower hendpoint hintact
  let C := M.componentOfAtomIn after.lower ⟨b, hendpointAfter.1⟩
  by_cases hfull : M.r106IsFullIn after.state C
  · refine ⟨hconnection, ?_⟩
    rcases hreason with hpair | hthree
    · obtain ⟨e', hne, he', b', hb', hsame⟩ := hpair
      have hsameAfter := p1218_sameLowerComponent_of_full_cut hpath htop hbottom
        hlower hendpointAfter.1 hfull
        (proposition1217_sameLowerComponent_symm hsame)
      have hb'C : b' ∈ C :=
        (p1218_sameLowerComponent_iff_mem hendpointAfter.1).mp hsameAfter
      have he'Intact : M.SegmentIntact after.state e' :=
        M.r106_segmentIntact_of_isFullIn hpath htop hbottom hfull hb'C
          (p1218_lowerEndpoint_mem_segmentAtoms hb')
      have he'After := p1218_udConnection_of_intact_cut hupper hlower he' he'Intact
      have hb'After := p1218_lowerEndpoint_of_intact_cut hupper hlower hb' he'Intact
      exact Or.inl ⟨e', hne, he'After, b, b', hendpointAfter, hb'After,
        proposition1217_sameLowerComponent_symm hsameAfter⟩
    · obtain ⟨a, hsame, hthree⟩ := hthree
      have hsameAfter := p1218_sameLowerComponent_of_full_cut hpath htop hbottom
        hlower hendpointAfter.1 hfull hsame
      have haC : a ∈ C :=
        (p1218_sameLowerComponent_iff_mem hendpointAfter.1).mp hsameAfter
      have hCstate : C ⊆ after.state :=
        (M.componentOfAtomIn_subset after.lower ⟨b, hendpointAfter.1⟩).trans
          (proposition1217_lower_subset_state after)
      have hfullBefore := M.r106_isFullIn_of_isFullIn_of_subset hpath hreg htop hbottom
        hstate hCstate hfull
      have hfour := hfullBefore a haC
      omega
  · obtain ⟨a, hsame, hthree⟩ := p1218_nonfull_lowerComponent_degreeThree htop hbottom
      hdegree hendpointAfter.1 hfull
    exact ⟨hconnection, Or.inr ⟨b, hendpointAfter, a, hsame, hthree⟩⟩

/-- The connections of a specified original set whose maximal ov-segments
are actually broken in the surviving state. -/
noncomputable def proposition1218BrokenUDConnections (M : RawIncidence)
    (after : M.proposition1217UD) (E : Finset M.Edge) : Finset M.Edge := by
  classical
  exact E.filter fun e => ¬ M.SegmentIntact after.state e

/-- All original good connections except the actually broken ones belong
to the finite set defined by the new object's existing good-UD predicate. -/
theorem proposition1218_goodUDConnections_retained
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {before after : M.proposition1217UD}
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state)
    (hdegree : ∀ a ∈ after.lower, 3 ≤ M.degreeIn after.state a)
    {E : Finset M.Edge}
    (hgood : ∀ e ∈ E, M.proposition1217IsGoodUDConnection before e) :
    E \ M.proposition1218BrokenUDConnections after E ⊆
      M.proposition1218GoodUDConnections after := by
  classical
  intro e he
  obtain ⟨heE, heUnbroken⟩ := Finset.mem_sdiff.mp he
  have hintact : M.SegmentIntact after.state e := by
    by_contra hbroken
    apply heUnbroken
    exact Finset.mem_filter.mpr ⟨heE, hbroken⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
    proposition1218_goodUDConnection_of_intact_cut hpath hreg htop hbottom
      hstate hupper hlower hdegree (hgood e heE) hintact⟩

/-- The structural retention theorem yields the quantitative lower bound
with the actual broken set.  Bounding its size is the separate charging
argument of each stage. -/
theorem proposition1218_goodUDConnections_card_after_cut
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {before after : M.proposition1217UD}
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state)
    (hdegree : ∀ a ∈ after.lower, 3 ≤ M.degreeIn after.state a)
    {E : Finset M.Edge}
    (hgood : ∀ e ∈ E, M.proposition1217IsGoodUDConnection before e) :
    (E.card : ℝ) - ((M.proposition1218BrokenUDConnections after E).card : ℝ) ≤
      ((M.proposition1218GoodUDConnections after).card : ℝ) :=
  proposition1218_surviving_card_lower
    (proposition1218_goodUDConnections_retained hpath hreg htop hbottom
      hstate hupper hlower hdegree hgood)

/-- The lower degree condition follows from canonical UD structure.  Its
fixed-end conditions give the DOWN monotonicity property on the partition;
degree is at least two, and the UD condition excludes degree two. -/
theorem proposition1218_lower_degree_three_le_of_canonical
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (hcanonical : M.proposition1217IsCanonicalUD hbond U)
    {a : M.Atom} (ha : a ∈ U.lower) :
    3 ≤ M.degreeIn U.state a := by
  classical
  have hcomplement : U.state \ U.upper = U.lower := by
    rw [← U.union_eq]
    exact Finset.union_sdiff_cancel_left U.disjoint_parts
  let st : DownState M := ⟨U.state, U.upper, ∅⟩
  have hmono : M.MonoDownProperty st := by
    change M.NoCTopFixedEndIn U.state (U.upper \ ∅) ∧
      M.NoCBottomFixedEndIn U.state (U.state \ (U.upper \ ∅))
    simpa only [Finset.sdiff_empty, hcomplement] using hcanonical.2
  have htwo := M.two_le_degreeIn_of_monoDownProperty hpath hacyclic hreg htop hbottom
    hmono (proposition1217_lower_subset_state U ha)
  have hne := hcanonical.1.2.2.2.1 a ha
  change 2 ≤ M.degreeIn U.state a at htwo
  omega

/-- In the canonical state reached by Stage 1, unbroken good connections
remain good without an independent assumption on lower-layer degrees.
Stage 3, which permits lower C-bottom fixed ends, uses the generic theorem. -/
theorem proposition1218_goodUDConnection_of_canonical_cut
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {before after : M.proposition1217UD}
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state)
    (hcanonical : M.proposition1217IsCanonicalUD hbond after)
    {e : M.Edge} (hgood : M.proposition1217IsGoodUDConnection before e)
    (hintact : M.SegmentIntact after.state e) :
    M.proposition1217IsGoodUDConnection after e :=
  proposition1218_goodUDConnection_of_intact_cut hpath hreg htop hbottom
    hstate hupper hlower
    (fun _ ha => proposition1218_lower_degree_three_le_of_canonical
      hpath hacyclic hreg htop hbottom hcanonical ha) hgood hintact

/-- A constructed free-cut remainder with canonical UD structure retains
all unbroken original good connections and cannot gain a full upper
component.  The constructor discharges the state and layer identities. -/
theorem proposition1218_afterFreeCut_good_and_full
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (A : Finset M.Atom)
    (hcanonical : M.proposition1217IsCanonicalUD hbond (U.afterFreeCut A))
    {E : Finset M.Edge}
    (hgood : ∀ e ∈ E, M.proposition1217IsGoodUDConnection U e) :
    (E \ M.proposition1218BrokenUDConnections (U.afterFreeCut A) E ⊆
      M.proposition1218GoodUDConnections (U.afterFreeCut A)) ∧
      M.proposition1217FullComponentNumber (U.afterFreeCut A) ≤
        M.proposition1217FullComponentNumber U := by
  refine ⟨?_, proposition1217FullComponentNumber_afterFreeCut_le hpath hreg htop hbottom U A⟩
  exact proposition1218_goodUDConnections_retained hpath hreg htop hbottom
    Finset.sdiff_subset rfl rfl
    (fun _ ha => proposition1218_lower_degree_three_le_of_canonical
      hpath hacyclic hreg htop hbottom hcanonical ha) hgood

end Boltzmann.Molecule.RawIncidence
