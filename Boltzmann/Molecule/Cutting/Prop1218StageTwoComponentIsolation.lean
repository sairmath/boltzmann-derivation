module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoTwoMarks
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseInvariant

/-!
# Isolation of an actual current lower component

The component uses surviving ordinary bonds in the whole current state.
Two lower atoms on one intact maximal ov-segment belong to the same such
component. Consequently, cutting inside one component preserves every port
form and degree at the other lower atoms. Upper atoms need not enjoy this
preservation, and the component is not asserted to be globally segment-closed.

These are structural bridges for component-local cutting. They neither
detach the lower carrier nor identify its whole-state degrees with degrees
in a different raw incidence, and do not assert Lemma 13.4's boundary charge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Map an actual ordinary path when its vertices and individual surviving
bonds map into the new carrier and state. -/
theorem p1218_postCutSameComponentWithin_map
    {S T A B : Finset M.Atom} (hAB : A ⊆ B)
    (edges : ∀ x ∈ A, ∀ y ∈ A,
      M.PostCutBondAdjacent S x y → M.PostCutBondAdjacent T x y)
    {x y : M.AtomIn A} (path : M.PostCutSameComponentWithin S A x y) :
    M.PostCutSameComponentWithin T B ⟨x.1, hAB x.2⟩ ⟨y.1, hAB y.2⟩ := by
  induction path with
  | rel u v adjacent =>
      exact M.postCutSameComponentWithin_rel _ _ (edges u.1 u.2 v.1 v.2 adjacent)
  | refl u => exact M.postCutSameComponentWithin_refl _
  | symm _ _ _ ih => exact M.postCutSameComponentWithin_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact M.postCutSameComponentWithin_trans ih₁ ih₂

/-- A smaller current state and carrier can only split an old component.
This is containment of the actual carriers, not monotonicity of their count. -/
theorem p1218_lowerComponent_mono {S T L K : Finset M.Atom}
    (hTS : T ⊆ S) (hKL : K ⊆ L) (a : M.Atom) :
    M.proposition1218StageTwoLowerComponent T K a ⊆
      M.proposition1218StageTwoLowerComponent S L a := by
  intro b hb
  obtain ⟨ha, hbK, path⟩ := (p1218_mem_lowerComponent T K a b).mp hb
  refine (p1218_mem_lowerComponent S L a b).mpr ⟨hKL ha, hKL hbK, ?_⟩
  exact p1218_postCutSameComponentWithin_map hKL
    (fun _ _ _ _ adjacent => M.postCutBondAdjacent_mono hTS adjacent) path

/-- A whole actual component is closed under surviving parents within lower. -/
theorem p1218_component_parentClosed {S L : Finset M.Atom} {a : M.Atom} :
    ∀ x ∈ M.proposition1218StageTwoLowerComponent S L a,
      ∀ y ∈ L, M.proposition1218LiveParent S y x →
        y ∈ M.proposition1218StageTwoLowerComponent S L a := by
  intro x hx y hy parent
  obtain ⟨ha, hxL, path⟩ := (p1218_mem_lowerComponent S L a x).mp hx
  refine (p1218_mem_lowerComponent S L a y).mpr ⟨ha, hy, ?_⟩
  exact M.postCutSameComponentWithin_trans
    (M.postCutSameComponentWithin_rel ⟨y, hy⟩ ⟨x, hxL⟩
      ((M.p1218_postCutBondAdjacent_iff_liveParent S y x).mpr (Or.inl parent))) path

/-- A lower ov-neighbour of a component atom stays in the original actual
component, even after further cuts in any part of the whole state. -/
theorem p1218_component_ovNeighbour
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} {T : Finset M.Atom} {x k : M.Atom}
    (hTS : T ⊆ U.state)
    (hx : x ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (hk : k ∈ U.lower)
    (hov : M.OvParentIn T x k ∨ M.OvParentIn T k x) :
    k ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a := by
  have hxL := p1218_lowerComponent_subset U.state U.lower a hx
  have same : k ∈ M.proposition1218StageTwoLowerComponent U.state U.lower x := by
    rcases hov with forward | backward
    · exact p1218_lowerComponent_of_ovParentIn hpath hno hxL
        (p1218_ovParentIn_mono hTS forward)
    · exact (p1218_mem_lowerComponent_comm U.state U.lower x k).mpr
        (p1218_lowerComponent_of_ovParentIn hpath hno hk
          (p1218_ovParentIn_mono hTS backward))
  rwa [p1218_lowerComponent_eq_of_mem hx] at same

/-- Intact maximal segments cannot meet two distinct actual lower components.
The claim is relative to lower; an upper atom on the segment is permitted. -/
theorem p1218_component_same_intact_segment
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a x y : M.Atom} {e : M.Edge} (intact : M.SegmentIntact U.state e)
    (hx : x ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (hxSeg : x ∈ M.segmentAtoms e) (hy : y ∈ U.lower)
    (hySeg : y ∈ M.segmentAtoms e) :
    y ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a := by
  by_cases equal : x = y
  · exact equal ▸ hx
  · exact p1218_component_ovNeighbour hpath hno (fun _ h => h) hx hy
      (M.ovParentIn_or_of_common_segment hpath intact hxSeg hySeg equal)

/-- Keeping every atom outside this component keeps every originally intact
segment through another lower atom. The converse follows from state inclusion. -/
theorem p1218_component_outside_segmentIntact
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a n : M.Atom} {T : Finset M.Atom} {e : M.Edge}
    (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T)
    (hn : n ∈ U.lower \ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (hnSeg : n ∈ M.segmentAtoms e) :
    M.SegmentIntact T e ↔ M.SegmentIntact U.state e := by
  classical
  constructor
  · exact fun intact => intact.mono hTS
  · intro intact b hb
    apply hkeep
    refine Finset.mem_sdiff.mpr ⟨intact hb, ?_⟩
    intro hbC
    exact (Finset.mem_sdiff.mp hn).2
      (p1218_component_same_intact_segment hpath hno intact hbC hb
        (Finset.mem_sdiff.mp hn).1 hnSeg)

/-- Exact whole-state port forms at lower atoms outside the component. -/
theorem p1218_component_outside_portForm
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} {T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T)
    {p : M.Port}
    (hp : M.portAtom p ∈ U.lower \
      M.proposition1218StageTwoLowerComponent U.state U.lower a) :
    M.portForm T p = M.portForm U.state p := by
  classical
  unfold portForm
  rw [p1218_component_outside_segmentIntact hpath hno hTS hkeep hp
    (M.portAtom_mem_segmentAtoms p)]

/-- Exact whole-state degree at lower atoms outside the component. -/
theorem p1218_component_outside_degree
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} {T : Finset M.Atom} {n : M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T)
    (hn : n ∈ U.lower \ M.proposition1218StageTwoLowerComponent U.state U.lower a) :
    M.degreeIn T n = M.degreeIn U.state n := by
  classical
  have ports : M.nonFixedPortsIn T n = M.nonFixedPortsIn U.state n := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases atAtom : M.portAtom p = n
    · rw [p1218_component_outside_portForm hpath hno hTS hkeep (atAtom.symm ▸ hn)]
    · simp only [atAtom, false_and]
  exact congrArg Finset.card ports

/-- In particular, cutting any subset of this component preserves all other
lower degrees. -/
theorem p1218_component_outside_degree_sdiff
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a n : M.Atom} {B : Finset M.Atom}
    (hB : B ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (hn : n ∈ U.lower \ M.proposition1218StageTwoLowerComponent U.state U.lower a) :
    M.degreeIn (U.state \ B) n = M.degreeIn U.state n := by
  classical
  apply p1218_component_outside_degree hpath hno Finset.sdiff_subset _ hn
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
    fun hxB => (Finset.mem_sdiff.mp hx).2 (hB hxB)⟩

/-- The entire actual component of an outside lower atom is unchanged by
cuts confined to this component. This also rules out newly created one-mark
components elsewhere when combined with the exact degree preservation. -/
theorem p1218_component_outside_component
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a b : M.Atom} {T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T)
    (hb : b ∈ U.lower \ M.proposition1218StageTwoLowerComponent U.state U.lower a) :
    M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) b =
      M.proposition1218StageTwoLowerComponent U.state U.lower b := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
  let D := M.proposition1218StageTwoLowerComponent U.state U.lower b
  have hbL := (Finset.mem_sdiff.mp hb).1
  have hbD : b ∈ D := p1218_lowerComponent_self hbL
  have outside : ∀ x ∈ D, x ∈ U.lower \ C := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨p1218_lowerComponent_subset _ _ _ hx, ?_⟩
    intro hxC
    have equal : D = C := p1218_lowerComponent_eq_of_overlap hx hxC
    apply (Finset.mem_sdiff.mp hb).2
    change b ∈ C
    rw [← equal]
    exact hbD
  have keepD : D ⊆ U.lower ∩ T := by
    intro x hx
    have out := Finset.mem_sdiff.mp (outside x hx)
    exact Finset.mem_inter.mpr ⟨out.1,
      hkeep (Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U out.1, out.2⟩)⟩
  apply Finset.Subset.antisymm
  · exact p1218_lowerComponent_mono hTS Finset.inter_subset_left b
  · intro x hx
    have path := p1218_lowerComponent_preconnected hbL ⟨x, hx⟩ ⟨b, hbD⟩
    refine (p1218_mem_lowerComponent T (U.lower ∩ T) b x).mpr
      ⟨keepD hbD, keepD hx, ?_⟩
    apply p1218_postCutSameComponentWithin_map keepD _ path
    intro y hy z _ adjacent
    obtain ⟨e, intact, direction⟩ := adjacent
    have hySeg : y ∈ M.segmentAtoms e := by
      rcases direction with forward | backward
      · exact (M.r106_mem_segmentAtoms_of_parentVia forward).1
      · exact (M.r106_mem_segmentAtoms_of_parentVia backward).2
    exact ⟨e, (p1218_component_outside_segmentIntact hpath hno hTS hkeep
      (outside y hy) hySeg).mpr intact, direction⟩

end Boltzmann.Molecule.RawIncidence
