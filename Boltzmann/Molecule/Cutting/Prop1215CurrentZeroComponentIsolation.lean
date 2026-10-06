module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentIsolation

/-!
# Current zero-attachment components do not affect outside port forms

Source: Definition 12.14(iii) and Proposition 12.15(3a)--(3b), pp.145--148.
The local zero test closes the actual lower component under surviving
ordinary bonds in the whole SAME state. The existing intact-segment path
theorem, applied with all of that state as lower, then puts every atom of
an intact segment touching the component inside it. Thus cuts confined to
the component preserve all outside port forms and degrees, including upper.

No ambient connectivity path is treated as a surviving path. The conclusion
applies to every intermediate state keeping the outside atoms, and does not
construct a cleanup execution or change the original Option 1 transition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2574_no_current_boundary
    (hbond : M.BondOrientationWellFormed) {S X W : Finset M.Atom}
    (zero : (M.udIntactBondsBetween hbond S X W).card = 0)
    {x y : M.Atom} (hx : x ∈ X) (hy : y ∈ W)
    (adjacent : M.PostCutBondAdjacent S x y) : False := by
  classical
  obtain ⟨e, intact, forward | backward⟩ := adjacent
  · let bond : M.BondEdge := ⟨e, forward.1⟩
    have parent : hbond.parentAtom bond ∈ X :=
      (hbond.eq_parentAtom_of_parentVia forward) ▸ hx
    have child : hbond.childAtom bond ∈ W :=
      (hbond.eq_childAtom_of_parentVia forward) ▸ hy
    have member := (M.ud_mem_udIntactBondsBetween hbond S X W bond).mpr
      ⟨Or.inl ⟨parent, child⟩, intact⟩
    have positive := Finset.card_pos.mpr ⟨bond, member⟩
    omega
  · let bond : M.BondEdge := ⟨e, backward.1⟩
    have parent : hbond.parentAtom bond ∈ W :=
      (hbond.eq_parentAtom_of_parentVia backward) ▸ hy
    have child : hbond.childAtom bond ∈ X :=
      (hbond.eq_childAtom_of_parentVia backward) ▸ hx
    have member := (M.ud_mem_udIntactBondsBetween hbond S X W bond).mpr
      ⟨Or.inr ⟨parent, child⟩, intact⟩
    have positive := Finset.card_pos.mpr ⟨bond, member⟩
    omega

private theorem c2574_current_component_absorbs
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD} {a : M.Atom}
    (zero : (M.udIntactBondsBetween hbond U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0)
    {x y : M.Atom}
    (hx : x ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (adjacent : M.PostCutBondAdjacent U.state x y) :
    y ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a := by
  have survives := (M.mem_of_postCutBondAdjacent adjacent).2
  have parts : y ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ survives
  rcases Finset.mem_union.mp parts with upper | lower
  · exact (c2574_no_current_boundary hbond zero hx upper adjacent).elim
  · obtain ⟨ha, hxL, path⟩ := (p1218_mem_lowerComponent U.state U.lower a x).mp hx
    refine (p1218_mem_lowerComponent U.state U.lower a y).mpr ⟨ha, lower, ?_⟩
    exact M.postCutSameComponentWithin_trans
      (M.postCutSameComponentWithin_rel ⟨y, lower⟩ ⟨x, hxL⟩
        (M.postCutBondAdjacent_symm adjacent)) path

private theorem c2574_intact_segment_subset_component
    (hpath : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {a : M.Atom}
    (zero : (M.udIntactBondsBetween hbond U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0)
    {e : M.Edge} {x : M.Atom} (intact : M.SegmentIntact U.state e)
    (hx : x ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (hxSeg : x ∈ M.segmentAtoms e) :
    M.segmentAtoms e ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower a := by
  classical
  let whole : M.proposition1217UD :=
    { state := U.state
      upper := ∅
      lower := U.state
      union_eq := Finset.empty_union _
      disjoint_parts := by simp }
  have noReverse : ∀ u ∈ whole.lower, ∀ v ∈ whole.upper, ¬ M.Parent u v := by
    intro _ _ v member
    have absent : v ∉ whole.upper := Finset.notMem_empty v
    exact (absent member).elim
  have xState := intact hxSeg
  intro y hySeg
  have same := p1218_component_same_intact_segment hpath (U := whole) noReverse
    intact (p1218_lowerComponent_self (show x ∈ whole.lower from xState)) hxSeg
    (show y ∈ whole.lower from intact hySeg) hySeg
  have path : M.PostCutSameComponentWithin U.state U.state
      ⟨y, intact hySeg⟩ ⟨x, xState⟩ :=
    (p1218_mem_lowerComponent_iff xState (intact hySeg)).mp same
  have along {u v : M.AtomIn U.state}
      (walk : M.PostCutSameComponentWithin U.state U.state u v) :
      u.1 ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a ↔
        v.1 ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a := by
    induction walk with
    | rel u v adjacent =>
        exact ⟨fun hu => c2574_current_component_absorbs hbond zero hu adjacent,
          fun hv => c2574_current_component_absorbs hbond zero hv
            (M.postCutBondAdjacent_symm adjacent)⟩
    | refl u => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (along path).mpr hx

/-- Every original segment through an outside atom is intact after the
confined cuts exactly when it was intact before them, with the same edge ID. -/
theorem q1215_currentZeroComponent_intact_outside
    (hpath : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {a : M.Atom}
    (zero : (M.udIntactBondsBetween hbond U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0)
    {T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T)
    {n : M.Atom} {e : M.Edge}
    (hn : n ∈ U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (hnSeg : n ∈ M.segmentAtoms e) :
    M.SegmentIntact T e ↔ M.SegmentIntact U.state e := by
  classical
  constructor
  · exact fun intact => intact.mono hTS
  · intro intact b hb
    apply hkeep
    refine Finset.mem_sdiff.mpr ⟨intact hb, ?_⟩
    intro member
    exact (Finset.mem_sdiff.mp hn).2
      (c2574_intact_segment_subset_component hpath hbond zero intact member hb hnSeg)

/-- Original port forms at every outside atom, including upper and Y,
are unchanged at every intermediate state keeping the outside atoms. -/
theorem q1215_currentZeroComponent_portForm_outside
    (hpath : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {a : M.Atom}
    (zero : (M.udIntactBondsBetween hbond U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0)
    {T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T)
    {p : M.Port}
    (hp : M.portAtom p ∈ U.state \
      M.proposition1218StageTwoLowerComponent U.state U.lower a) :
    M.portForm T p = M.portForm U.state p := by
  classical
  unfold portForm
  rw [q1215_currentZeroComponent_intact_outside hpath hbond zero hTS hkeep hp
    (M.portAtom_mem_segmentAtoms p)]

/-- The degree of every outside atom is preserved in the same whole state,
not recomputed in a detached component. -/
theorem q1215_currentZeroComponent_degree_outside
    (hpath : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {a : M.Atom}
    (zero : (M.udIntactBondsBetween hbond U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0)
    {T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T)
    {n : M.Atom}
    (hn : n ∈ U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a) :
    M.degreeIn T n = M.degreeIn U.state n := by
  classical
  have ports : M.nonFixedPortsIn T n = M.nonFixedPortsIn U.state n := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases atAtom : M.portAtom p = n
    · rw [q1215_currentZeroComponent_portForm_outside hpath hbond zero hTS hkeep
        (atAtom.symm ▸ hn)]
    · simp only [atAtom, false_and]
  exact congrArg Finset.card ports

end Boltzmann.Molecule.RawIncidence
