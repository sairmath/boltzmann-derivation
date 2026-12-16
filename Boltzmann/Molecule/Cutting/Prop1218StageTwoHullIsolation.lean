module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentIsolation

/-!
# Isolation of an actual union of lower components

The selected hull is the union of the ordinary lower components meeting
the given seeds, with all components computed using bonds surviving in
the original whole state. Its saturation under those actual components
extends the component-isolation argument to the complete selected hull.

If every original atom outside the hull is retained, every intact maximal
ov-segment through an outside lower atom is retained. Hence its whole-state
port forms and degree, its whole ordinary lower component, and ov-adjacency
between outside lower atoms are unchanged. Upper atoms on the same segments
are included in the state comparison; their degrees are not asserted to be
unchanged. No detached incidence or numerical gain is supplied or produced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Cutting only inside a union of whole actual lower components preserves
every intact maximal segment through an outside lower atom. -/
theorem p1218_hull_outside_segmentIntact
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {A T : Finset M.Atom} {n : M.Atom} {e : M.Edge}
    (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoComponentHull U.state U.lower A ⊆ T)
    (hn : n ∈ U.lower \ M.proposition1218StageTwoComponentHull U.state U.lower A)
    (hnSeg : n ∈ M.segmentAtoms e) :
    M.SegmentIntact T e ↔ M.SegmentIntact U.state e := by
  classical
  constructor
  · exact fun intact => intact.mono hTS
  · intro intact b hb
    apply hkeep
    refine Finset.mem_sdiff.mpr ⟨intact hb, ?_⟩
    intro hbH
    have hbLower := p1218_componentHull_subset U.state U.lower A hbH
    have same := p1218_component_same_intact_segment hpath hno intact
      (p1218_lowerComponent_self hbLower) hb (Finset.mem_sdiff.mp hn).1 hnSeg
    exact (Finset.mem_sdiff.mp hn).2
      (p1218_lowerComponent_subset_componentHull hbH same)

/-- Whole-state port forms are unchanged at lower atoms outside the hull. -/
theorem p1218_hull_outside_portForm
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {A T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoComponentHull U.state U.lower A ⊆ T)
    {p : M.Port}
    (hp : M.portAtom p ∈ U.lower \
      M.proposition1218StageTwoComponentHull U.state U.lower A) :
    M.portForm T p = M.portForm U.state p := by
  classical
  unfold portForm
  rw [p1218_hull_outside_segmentIntact hpath hno hTS hkeep hp
    (M.portAtom_mem_segmentAtoms p)]

/-- Whole-state degree is unchanged at every outside lower atom. -/
theorem p1218_hull_outside_degree
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {A T : Finset M.Atom} {n : M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoComponentHull U.state U.lower A ⊆ T)
    (hn : n ∈ U.lower \ M.proposition1218StageTwoComponentHull U.state U.lower A) :
    M.degreeIn T n = M.degreeIn U.state n := by
  classical
  have ports : M.nonFixedPortsIn T n = M.nonFixedPortsIn U.state n := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases atAtom : M.portAtom p = n
    · rw [p1218_hull_outside_portForm hpath hno hTS hkeep (atAtom.symm ▸ hn)]
    · simp only [atAtom, false_and]
  exact congrArg Finset.card ports

/-- The entire actual ordinary component of an outside lower atom is
retained, including all its original ordinary path vertices and bonds. -/
theorem p1218_hull_outside_component
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {A T : Finset M.Atom} {b : M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoComponentHull U.state U.lower A ⊆ T)
    (hb : b ∈ U.lower \ M.proposition1218StageTwoComponentHull U.state U.lower A) :
    M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) b =
      M.proposition1218StageTwoLowerComponent U.state U.lower b := by
  classical
  let H := M.proposition1218StageTwoComponentHull U.state U.lower A
  let D := M.proposition1218StageTwoLowerComponent U.state U.lower b
  have hbL := (Finset.mem_sdiff.mp hb).1
  have hbD : b ∈ D := p1218_lowerComponent_self hbL
  have outside : ∀ x ∈ D, x ∈ U.lower \ H := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨p1218_lowerComponent_subset _ _ _ hx, ?_⟩
    intro hxH
    apply (Finset.mem_sdiff.mp hb).2
    apply p1218_lowerComponent_subset_componentHull hxH
    rw [p1218_lowerComponent_eq_of_mem hx]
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
    exact ⟨e, (p1218_hull_outside_segmentIntact hpath hno hTS hkeep
      (outside y hy) hySeg).mpr intact, direction⟩

/-- Current ov-adjacency between outside lower atoms is exactly its
original whole-state relation, using the same directed witness ports. -/
theorem p1218_hull_outside_ovAdjacent
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {A T : Finset M.Atom} {n m : M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \ M.proposition1218StageTwoComponentHull U.state U.lower A ⊆ T)
    (hn : n ∈ U.lower \ M.proposition1218StageTwoComponentHull U.state U.lower A)
    (hm : m ∈ U.lower \ M.proposition1218StageTwoComponentHull U.state U.lower A) :
    M.proposition1218OvAdjacentIn T n m ↔
      M.proposition1218OvAdjacentIn U.state n m := by
  have restore {x y : M.Atom}
      (hx : x ∈ U.lower \ M.proposition1218StageTwoComponentHull U.state U.lower A)
      (parent : M.OvParentIn U.state x y) : M.OvParentIn T x y := by
    obtain ⟨p, atom, side, intact, ne, sees⟩ := parent
    exact ⟨p, atom, side,
      (p1218_hull_outside_segmentIntact hpath hno hTS hkeep
        (atom.symm ▸ hx) (M.portAtom_mem_segmentAtoms p)).mpr intact, ne, sees⟩
  constructor
  · intro adjacent
    rcases adjacent with forward | backward
    · exact Or.inl (p1218_ovParentIn_mono hTS forward)
    · exact Or.inr (p1218_ovParentIn_mono hTS backward)
  · intro adjacent
    rcases adjacent with forward | backward
    · exact Or.inl (restore hn forward)
    · exact Or.inr (restore hm backward)

end Boltzmann.Molecule.RawIncidence
