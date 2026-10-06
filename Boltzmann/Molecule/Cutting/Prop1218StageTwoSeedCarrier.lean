module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedSets
public import Boltzmann.Molecule.Cutting.Prop1218StageOneCleanup

/-!
# Section 13.5: the actual lower components selected by the seeds

Source: arXiv:2408.07818v3, printed pages 166--168.  All degrees and surviving
bonds below are evaluated in the same whole current state `S`.  The carrier
`L` restricts the ordinary paths.  Taking the union of the components meeting
the seeds therefore selects whole actual lower components, including their
unmarked atoms.  It does not take components of the ambient uncut molecule.

The large-branch carrier selects the components meeting `Z0`; every such
component contains at least two degree-three atoms.  The later carrier selects
the components meeting `Z ∪ Y`; its degree-three atoms are exactly `Z`.
Consequently `Y \ Z` consists of degree-four atoms when lower degrees are
three or four, and replacing `Y` by this set preserves the seeds' union.

The last path lemma records why an intact ov-parent with lower endpoints has
its actual serial path in the lower carrier.  It uses the UD no-reverse
condition, rather than the stronger and generally false requirement that the
entire maximal ov-segment lie in the lower carrier.

These are source selection and carrier facts, not an execution of 3COMPDN
or a proof of its quantitative gain.  No detached output-port identification
or boundary-loss estimate is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Union of the actual lower components containing the given seeds. -/
noncomputable def proposition1218StageTwoComponentHull (M : RawIncidence)
    (S L A : Finset M.Atom) : Finset M.Atom := by
  classical
  exact A.biUnion (M.proposition1218StageTwoLowerComponent S L)

/-- Every selected atom lies in the lower carrier. -/
theorem p1218_componentHull_subset (S L A : Finset M.Atom) :
    M.proposition1218StageTwoComponentHull S L A ⊆ L := by
  classical
  intro a ha
  obtain ⟨b, _, hab⟩ := Finset.mem_biUnion.mp ha
  exact p1218_lowerComponent_subset S L b hab

/-- Seeds in the lower carrier belong to the selected union. -/
theorem p1218_subset_componentHull {S L A : Finset M.Atom} (hA : A ⊆ L) :
    A ⊆ M.proposition1218StageTwoComponentHull S L A := by
  classical
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨a, ha, p1218_lowerComponent_self (hA ha)⟩

/-- Selection is saturated under actual lower connectivity. -/
theorem p1218_lowerComponent_subset_componentHull {S L A : Finset M.Atom}
    {a : M.Atom} (ha : a ∈ M.proposition1218StageTwoComponentHull S L A) :
    M.proposition1218StageTwoLowerComponent S L a ⊆
      M.proposition1218StageTwoComponentHull S L A := by
  classical
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp ha
  intro c hc
  have eqc := p1218_lowerComponent_eq_of_mem hab
  rw [eqc] at hc
  exact Finset.mem_biUnion.mpr ⟨b, hb, hc⟩

/-- The source large-branch carrier is the union of the components meeting
`Z0`, with all unmarked atoms in those components retained. -/
noncomputable def proposition1218StageTwoLargeCarrier (M : RawIncidence)
    (S L : Finset M.Atom) : Finset M.Atom :=
  M.proposition1218StageTwoComponentHull S L (M.proposition1218StageTwoZ0 S L)

/-- The later source carrier is the union of the components meeting `Z ∪ Y`.
In particular it includes components with no degree-three atom if they meet Y. -/
noncomputable def proposition1218StageTwoSelectedCarrier (M : RawIncidence)
    (S L Y : Finset M.Atom) : Finset M.Atom :=
  M.proposition1218StageTwoComponentHull S L (M.proposition1218StageTwoZ S L Y ∪ Y)

/-- Every component selected for the large branch has at least two marked
atoms, measured by whole-state degree. -/
theorem p1218_largeCarrier_component_marks {S L : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ M.proposition1218StageTwoLargeCarrier S L) :
    2 ≤ ((M.proposition1218StageTwoLowerComponent S L a) ∩
      M.proposition1218StageTwoDegreeThree S L).card := by
  classical
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp ha
  have eqc := p1218_lowerComponent_eq_of_mem hab
  rw [eqc]
  exact (Finset.mem_filter.mp hb).2

/-- The degree-three set of the actual large-branch carrier is exactly Z0.
The state in `degreeIn` is still S, rather than the smaller carrier. -/
theorem p1218_largeCarrier_degreeThree (S L : Finset M.Atom) :
    M.proposition1218StageTwoDegreeThree S
      (M.proposition1218StageTwoLargeCarrier S L) =
      M.proposition1218StageTwoZ0 S L := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨hcarrier, hdegree⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨p1218_componentHull_subset S L _ hcarrier, hdegree⟩,
      p1218_largeCarrier_component_marks hcarrier⟩
  · intro ha
    have hthree := (Finset.mem_filter.mp ha).1
    have lower : M.proposition1218StageTwoZ0 S L ⊆ L := by
      intro b hb
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    exact Finset.mem_filter.mpr ⟨p1218_subset_componentHull lower ha,
      (Finset.mem_filter.mp hthree).2⟩

/-- The later carrier contains the seeds and is contained in lower. -/
theorem p1218_selectedCarrier_bounds {S L Y : Finset M.Atom} (hY : Y ⊆ L) :
    M.proposition1218StageTwoZ S L Y ∪ Y ⊆
        M.proposition1218StageTwoSelectedCarrier S L Y ∧
      M.proposition1218StageTwoSelectedCarrier S L Y ⊆ L := by
  classical
  refine ⟨p1218_subset_componentHull ?_, p1218_componentHull_subset S L _⟩
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact (Finset.mem_filter.mp (p1218_stageTwoZ_subset_degreeThree S L Y ha)).1
  · exact hY ha

/-- A degree-three atom in a component meeting Y belongs to Z: its component
has either exactly one mark or at least two marks. -/
theorem p1218_mem_Z_of_degreeThree_meetsY {S L Y : Finset M.Atom}
    {a : M.Atom} (ha : a ∈ M.proposition1218StageTwoDegreeThree S L)
    (hmeet : (M.proposition1218StageTwoLowerComponent S L a ∩ Y).Nonempty) :
    a ∈ M.proposition1218StageTwoZ S L Y := by
  classical
  have lower := (Finset.mem_filter.mp ha).1
  have hself : a ∈ M.proposition1218StageTwoLowerComponent S L a ∩
      M.proposition1218StageTwoDegreeThree S L :=
    Finset.mem_inter.mpr ⟨p1218_lowerComponent_self lower, ha⟩
  have positive := Finset.card_pos.mpr ⟨a, hself⟩
  by_cases htwo : 2 ≤ (M.proposition1218StageTwoLowerComponent S L a ∩
      M.proposition1218StageTwoDegreeThree S L).card
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha, htwo⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨ha, by omega, hmeet⟩))

/-- All degree-three atoms in the later selected carrier are precisely Z.
This is proved from actual component membership, not supplied as a certificate. -/
theorem p1218_selectedCarrier_degreeThree {S L Y : Finset M.Atom} (hY : Y ⊆ L) :
    M.proposition1218StageTwoDegreeThree S
      (M.proposition1218StageTwoSelectedCarrier S L Y) =
      M.proposition1218StageTwoZ S L Y := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨hcarrier, hdegree⟩ := Finset.mem_filter.mp ha
    have hthree : a ∈ M.proposition1218StageTwoDegreeThree S L :=
      Finset.mem_filter.mpr ⟨(p1218_selectedCarrier_bounds hY).2 hcarrier, hdegree⟩
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp hcarrier
    have eqc := p1218_lowerComponent_eq_of_mem hab
    rcases Finset.mem_union.mp hb with hbZ | hbY
    · rcases Finset.mem_union.mp hbZ with hb0 | hb1
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨hthree, eqc.symm ▸ (Finset.mem_filter.mp hb0).2⟩))
      · have hmeet := (Finset.mem_filter.mp hb1).2.2
        rw [← eqc] at hmeet
        exact p1218_mem_Z_of_degreeThree_meetsY hthree hmeet
    · apply p1218_mem_Z_of_degreeThree_meetsY hthree
      rw [eqc]
      exact ⟨b, Finset.mem_inter.mpr ⟨p1218_lowerComponent_self (hY hbY), hbY⟩⟩
  · intro ha
    exact Finset.mem_filter.mpr
      ⟨(p1218_selectedCarrier_bounds hY).1 (Finset.mem_union_left _ ha),
      (Finset.mem_filter.mp (p1218_stageTwoZ_subset_degreeThree S L Y ha)).2⟩

/-- An omitted lower component has at most one mark and does not meet Y. -/
theorem p1218_unselected_component {S L Y : Finset M.Atom}
    {a : M.Atom} (ha : a ∈ L)
    (hout : a ∉ M.proposition1218StageTwoSelectedCarrier S L Y) :
    (M.proposition1218StageTwoLowerComponent S L a ∩
        M.proposition1218StageTwoDegreeThree S L).card ≤ 1 ∧
      M.proposition1218StageTwoLowerComponent S L a ∩ Y = ∅ := by
  classical
  have omitted (b : M.Atom) (hb : b ∈ M.proposition1218StageTwoLowerComponent S L a)
      (hseed : b ∈ M.proposition1218StageTwoZ S L Y ∪ Y) : False := by
    apply hout
    apply Finset.mem_biUnion.mpr
    refine ⟨b, hseed, ?_⟩
    rw [p1218_lowerComponent_eq_of_mem hb]
    exact p1218_lowerComponent_self ha
  constructor
  · by_contra hnot
    have htwo : 2 ≤ (M.proposition1218StageTwoLowerComponent S L a ∩
        M.proposition1218StageTwoDegreeThree S L).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 <
      (M.proposition1218StageTwoLowerComponent S L a ∩
        M.proposition1218StageTwoDegreeThree S L).card)
    obtain ⟨hba, hbthree⟩ := Finset.mem_inter.mp hb
    have hb0 : b ∈ M.proposition1218StageTwoZ0 S L := by
      apply Finset.mem_filter.mpr
      refine ⟨hbthree, ?_⟩
      rw [p1218_lowerComponent_eq_of_mem hba]
      exact htwo
    exact omitted b hba (Finset.mem_union_left _
      (Finset.mem_union_left _ hb0))
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hba, hbY⟩ := Finset.mem_inter.mp hb
    exact omitted b hba (Finset.mem_union_right _ hbY)

/-- Removing degree-three seeds from Y preserves its union with Z. -/
theorem p1218_Y_sdiff_Z_union (S L Y : Finset M.Atom) :
    M.proposition1218StageTwoZ S L Y ∪ (Y \ M.proposition1218StageTwoZ S L Y) =
      M.proposition1218StageTwoZ S L Y ∪ Y := by
  classical
  exact Finset.union_sdiff_self_eq_union

/-- Under the actual lower degree bounds the remaining Y atoms have degree
four, as required by the strict seed convention of Definition 13.10. -/
theorem p1218_Y_sdiff_Z_degree_four {S L Y : Finset M.Atom} (hY : Y ⊆ L)
    (hdegree : ∀ a ∈ L, 3 ≤ M.degreeIn S a ∧ M.degreeIn S a ≤ 4) :
    ∀ a ∈ Y \ M.proposition1218StageTwoZ S L Y, M.degreeIn S a = 4 := by
  classical
  intro a ha
  obtain ⟨haY, haZ⟩ := Finset.mem_sdiff.mp ha
  have bounds := hdegree a (hY haY)
  by_contra hnot
  have three : M.degreeIn S a = 3 := by omega
  apply haZ
  apply p1218_mem_Z_of_degreeThree_meetsY (Finset.mem_filter.mpr ⟨hY haY, three⟩)
  exact ⟨a, Finset.mem_inter.mpr ⟨p1218_lowerComponent_self (hY haY), haY⟩⟩

/-- The literal bond path underlying an intact serial chain lies in lower.
Every intermediate O atom is provided by a serial step of the original chain. -/
theorem p1218_lower_connected_of_intact_oSerialChain
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e f : M.Edge} (chain : Relation.ReflTransGen M.OSerialNext e f) :
    ∀ c a : M.Atom, M.EdgeAtAtomOnSide c .top e →
      M.EdgeAtAtomOnSide a .bottom f → M.SegmentIntact U.state f →
      ∀ ha : a ∈ U.lower, ∃ hc : c ∈ U.lower,
        M.PostCutSameComponentWithin U.state U.lower ⟨c, hc⟩ ⟨a, ha⟩ := by
  induction chain with
  | refl =>
      intro c a hc ha intact haLower
      have hcLower := p1218_lower_of_intact_oSerialChain hpath hno
        (Relation.ReflTransGen.refl) c a hc ha intact haLower
      refine ⟨hcLower, M.postCutSameComponentWithin_rel _ _ ?_⟩
      exact ⟨_, intact, Or.inr (M.parentVia_of_edgeAtAtomOnSide hpath ha hc)⟩
  | @tail g f' _ step ih =>
      intro c a hc ha intact haLower
      have same := M.sameMaximalOvSegment_of_oSerialNext step
      obtain ⟨o, _, hoBottom, hoTop, _⟩ := step
      have hoLower := p1218_lower_of_intact_oSerialChain hpath hno
        (Relation.ReflTransGen.refl) o a hoTop ha intact haLower
      have intactPrefix : M.SegmentIntact U.state g :=
        (M.segmentIntact_congr U.state same).mpr intact
      obtain ⟨hcLower, hco⟩ := ih c o hc hoBottom intactPrefix hoLower
      refine ⟨hcLower, M.postCutSameComponentWithin_trans hco
        (M.postCutSameComponentWithin_rel _ _ ?_)⟩
      exact ⟨_, intact, Or.inr (M.parentVia_of_edgeAtAtomOnSide hpath ha hoTop)⟩

/-- A current-state ov-parent from lower has its child in the same actual
lower component.  No claim is made that the whole maximal segment is lower. -/
theorem p1218_lowerComponent_of_ovParentIn
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {a b : M.Atom} (ha : a ∈ U.lower) (hab : M.OvParentIn U.state a b) :
    b ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a := by
  classical
  obtain ⟨p, hpAtom, hpSide, intact, _, sees⟩ := hab
  rcases sees with ⟨_, low, hlow, chain⟩ | ⟨hside, _⟩
  · have haSide : M.EdgeAtAtomOnSide a .bottom (M.portEdge p) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpAtom, hpSide, rfl⟩
    obtain ⟨hb, connected⟩ := p1218_lower_connected_of_intact_oSerialChain
      hpath hno chain b a hlow haSide intact ha
    exact (p1218_mem_lowerComponent U.state U.lower a b).mpr ⟨ha, hb, connected⟩
  · exact Side.noConfusion (hpSide.symm.trans hside)

end Boltzmann.Molecule.RawIncidence
