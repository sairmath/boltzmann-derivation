module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectCharge
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectDegree
public import Boltzmann.Molecule.Cutting.Prop1218StageOneCharge
public import Boltzmann.Molecule.Cutting.Prop1218PostCutComponents

/-!
# Actual connection loss at the SELECT lower cut

An original UD edge broken by the actual free cut maps to its original
maximal ov-segment, intact before the cut and meeting the removed set and
the upper layer. The no-reverse law makes that map injective on original
UD edges. Thus the proved SELECT segment charge bounds the actual broken
connections of any specified original edge carrier.

The same SELECT output supplies degree three or four on the remaining
lower layer. Existing retention and surviving-bond component theorems
therefore keep each unbroken good connection good in the actual remainder.
These conclusions concern the immediate lower-cut state; they neither
construct the later upper cleanup nor assume post-cut canonical structure
or absence of lower bottom fixed ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Actual broken original UD edges inject into the original intact
maximal classes crossing the cut set and the upper carrier. The cut set
is arbitrary; the injection uses edge identities, including parallel bonds. -/
theorem p1218_brokenUDConnections_card_le_upperCrossingSegments
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge}
    (hE : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    (A : Finset M.Atom) :
    (M.proposition1218BrokenUDConnections (U.afterFreeCut A) E).card ≤
      (M.proposition1218StageThreeUpperCrossingSegments U A).card := by
  classical
  let lost := M.proposition1218BrokenUDConnections (U.afterFreeCut A) E
  let crossing := M.proposition1218StageThreeUpperCrossingSegments U A
  have labelMember (e : lost) : M.maximalOvSegmentOf e.1 ∈ crossing := by
    have heE : e.1 ∈ E := (Finset.mem_filter.mp e.2).1
    have through := proposition1218_brokenUDConnections_subset_through_cut hE A e.2
    obtain ⟨a, ha, atAtom⟩ := Finset.mem_biUnion.mp through
    have aSegment : a ∈ M.segmentAtoms e.1 := (Finset.mem_filter.mp atAtom).2
    obtain ⟨intact, u, hu, b, _, ends⟩ := hE e.1 heE
    have uSegment := (p1218_endpoints_mem_segmentAtoms ends).1
    exact Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, intact, a, ha, aSegment, u, hu, uSegment⟩, rfl⟩
  let f : lost → crossing := fun e => ⟨M.maximalOvSegmentOf e.1, labelMember e⟩
  have injective : Function.Injective f := by
    intro e g equal
    apply Subtype.ext
    have sameLabel : M.maximalOvSegmentOf e.1 = M.maximalOvSegmentOf g.1 :=
      congrArg Subtype.val equal
    have sameEdges : M.maximalOvSegmentEdges e.1 = M.maximalOvSegmentEdges g.1 :=
      congrArg Subtype.val sameLabel
    exact p1218_udConnection_eq_of_sameMaximalOvSegment hpath hno
      (hE e.1 (Finset.mem_filter.mp e.2).1)
      (hE g.1 (Finset.mem_filter.mp g.2).1)
      ((M.maximalOvSegmentEdges_eq_iff e.1 g.1).mp sameEdges)
  exact Finset.card_le_card_of_injective injective

/-- The same SELECT output bounds the actual broken connections of any
specified original UD-edge carrier, in its immediate free-cut remainder. -/
theorem p1218_selectOutput_brokenUDConnections_card_le
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : ℕ}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    {E : Finset M.Edge}
    (hE : ∀ e ∈ E, M.proposition1217IsUDConnection U e) :
    (M.proposition1218BrokenUDConnections (U.afterFreeCut (G.biUnion id)) E).card ≤
      10 * (M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoZ U.state U.lower Y) + Y.card) := by
  have bound := p1218_brokenUDConnections_card_le_upperCrossingSegments hpath
    (proposition1218StageOneInvariant_of_canonical canonical).noReverse hE (G.biUnion id)
  exact bound.trans (p1218_selectOutput_segment_bound
    hpath hacyclic hreg htop hbottom hnoTwo canonical output)

/-- Unbroken original good connections remain in the actual good-edge
carrier and have witnesses connected through surviving lower bonds. The
required lower degree regime is produced by the same SELECT output. -/
theorem p1218_selectOutput_goodUDConnections_retained
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : ℕ}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    {E : Finset M.Edge}
    (hgood : ∀ e ∈ E, M.proposition1217IsGoodUDConnection U e) :
    (E \ M.proposition1218BrokenUDConnections (U.afterFreeCut (G.biUnion id)) E ⊆
      M.proposition1218GoodUDConnections (U.afterFreeCut (G.biUnion id))) ∧
      ∀ e ∈ E \ M.proposition1218BrokenUDConnections (U.afterFreeCut (G.biUnion id)) E,
        M.proposition1218PostCutGoodUDConnection (U.afterFreeCut (G.biUnion id)) e := by
  classical
  let W := U.afterFreeCut (G.biUnion id)
  have degrees := p1218_selectOutput_lower_degrees
    hpath hacyclic hreg htop hbottom hnoTwo canonical output
  have lowerDegree : ∀ a ∈ W.lower, 3 ≤ M.degreeIn W.state a := by
    intro a ha
    obtain ⟨lower, alive⟩ := Finset.mem_inter.mp ha
    have remaining : a ∈ U.lower \ G.biUnion id :=
      Finset.mem_sdiff.mpr ⟨lower, (Finset.mem_sdiff.mp alive).2⟩
    have degree := degrees a remaining
    change 3 ≤ M.degreeIn (U.state \ G.biUnion id) a
    omega
  have retained : E \ M.proposition1218BrokenUDConnections W E ⊆
      M.proposition1218GoodUDConnections W :=
    proposition1218_goodUDConnections_retained hpath hreg htop hbottom
      Finset.sdiff_subset rfl rfl lowerDegree hgood
  refine ⟨retained, ?_⟩
  intro e he
  have good : M.proposition1217IsGoodUDConnection W e :=
    (Finset.mem_filter.mp (retained he)).2
  exact proposition1218_postCutGoodUDConnection_of_good
    hpath htop hbottom lowerDegree good

/-- The actual immediate SELECT remainder retains the original good-edge
count minus the proved segment charge. No connection-loss estimate is
assumed, and the original finite edge carrier remains explicit. -/
theorem p1218_selectOutput_goodUDConnections_card_lower
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : ℕ}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    {E : Finset M.Edge}
    (hgood : ∀ e ∈ E, M.proposition1217IsGoodUDConnection U e) :
    (E.card : ℝ) - 10 *
        ((M.proposition1218OvComponentNumber U.state
          (M.proposition1218StageTwoZ U.state U.lower Y) : ℝ) + (Y.card : ℝ)) ≤
      ((M.proposition1218GoodUDConnections (U.afterFreeCut (G.biUnion id))).card : ℝ) := by
  classical
  have retained := p1218_selectOutput_goodUDConnections_retained
    hpath hacyclic hreg htop hbottom hnoTwo canonical output hgood
  have count := proposition1218_surviving_card_lower retained.1
  have loss := p1218_selectOutput_brokenUDConnections_card_le
    hpath hacyclic hreg htop hbottom hnoTwo canonical output
    (fun e he => (hgood e he).1)
  have lossReal :
      ((M.proposition1218BrokenUDConnections (U.afterFreeCut (G.biUnion id)) E).card : ℝ) ≤
        10 * ((M.proposition1218OvComponentNumber U.state
          (M.proposition1218StageTwoZ U.state U.lower Y) : ℝ) + (Y.card : ℝ)) := by
    exact_mod_cast loss
  linarith

end Boltzmann.Molecule.RawIncidence
