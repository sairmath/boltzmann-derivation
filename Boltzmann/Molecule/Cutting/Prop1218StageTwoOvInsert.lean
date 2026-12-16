module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvComponents
public import Boltzmann.Molecule.Cutting.PieceShape
public import Boltzmann.Molecule.Cutting.OvAdjacentIn

/-!
# The component cost of inserting current degree-three atoms

The state stays fixed while the carrier of the restricted ov-component
relation is enlarged. Old components untouched by the inserted atom map
injectively to new components other than its own. Thus the decrease is
bounded by the number of touching old components minus one.

Touching components, rather than individual neighboring atoms, inject
into the actual non-fixed ports of the inserted atom. Two representatives
assigned the same port lie on its same intact whole maximal ov-segment,
so they are directly ov-adjacent inside the old carrier. This retains all
serial O atoms and needs neither an all-C assumption nor a bound on the
number of atoms on a segment. Degree three consequently costs at most two
components, and finite insertion gives the corresponding union bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Old restricted ov-components with a representative adjacent to q in
the same whole state. This counts classes, not adjacent atoms. -/
noncomputable def proposition1218OvTouchingComponents (M : RawIncidence)
    (T A : Finset M.Atom) (q : M.Atom) :
    Finset (M.proposition1218OvComponent T A) := by
  classical
  exact (Finset.univ.filter fun a : M.AtomIn A =>
    M.proposition1218OvAdjacentIn T q a.1).image
      (M.proposition1218AtomOvComponent T A)

private theorem ovInsert_untouched_path
    (T A : Finset M.Atom) (q : M.Atom)
    (c : M.proposition1218OvComponent T A)
    (untouched : c ∉ M.proposition1218OvTouchingComponents T A q)
    {x y : M.AtomIn (insert q A)}
    (path : M.proposition1218SameOvComponentWithin T (insert q A) x y) :
    (∃ hx : x.1 ∈ A, M.proposition1218AtomOvComponent T A ⟨x.1, hx⟩ = c) ↔
      (∃ hy : y.1 ∈ A, M.proposition1218AtomOvComponent T A ⟨y.1, hy⟩ = c) := by
  classical
  have forward {u v : M.AtomIn (insert q A)}
      (edge : M.proposition1218OvAdjacentIn T u.1 v.1)
      (member : ∃ hu : u.1 ∈ A,
        M.proposition1218AtomOvComponent T A ⟨u.1, hu⟩ = c) :
      ∃ hv : v.1 ∈ A, M.proposition1218AtomOvComponent T A ⟨v.1, hv⟩ = c := by
    obtain ⟨hu, equal⟩ := member
    rcases Finset.mem_insert.mp v.2 with atInserted | old
    · exfalso
      apply untouched
      have adjacent : M.proposition1218OvAdjacentIn T q u.1 := by
        simpa only [atInserted] using proposition1218_ovAdjacentIn_symm edge
      exact Finset.mem_image.mpr ⟨⟨u.1, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, adjacent⟩, equal⟩
    · refine ⟨old, ?_⟩
      have same : M.proposition1218SameOvComponentWithin T A ⟨u.1, hu⟩ ⟨v.1, old⟩ :=
        Relation.EqvGen.rel _ _ edge
      exact ((M.proposition1218_atomOvComponent_eq_iff T A _ _).mpr same).symm.trans equal
  induction path with
  | rel u v edge =>
      exact ⟨forward edge, forward (proposition1218_ovAdjacentIn_symm edge)⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- The finite insertion bound for the restricted equivalence closure.
Only old classes that touch q can merge into its new class. -/
theorem p1218_ovComponentNumber_insert_le_touching
    (T A : Finset M.Atom) (q : M.Atom) (hq : q ∉ A) :
    M.proposition1218OvComponentNumber T A + 1 ≤
      M.proposition1218OvComponentNumber T (insert q A) +
        (M.proposition1218OvTouchingComponents T A q).card := by
  classical
  letI := Fintype.ofFinite (M.proposition1218OvComponent T A)
  letI := Fintype.ofFinite (M.proposition1218OvComponent T (insert q A))
  let touching := M.proposition1218OvTouchingComponents T A q
  let inclusion := M.proposition1218OvComponentIncl T (Finset.subset_insert q A)
  let qclass := M.proposition1218AtomOvComponent T (insert q A)
    ⟨q, Finset.mem_insert_self q A⟩
  have away (c : M.proposition1218OvComponent T A) (hc : c ∉ touching) :
      inclusion c ≠ qclass := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    intro equal
    have path : M.proposition1218SameOvComponentWithin T (insert q A)
        ⟨a.1, Finset.mem_insert_of_mem a.2⟩ ⟨q, Finset.mem_insert_self q A⟩ :=
      (M.proposition1218_atomOvComponent_eq_iff T (insert q A) _ _).mp equal
    have stable := ovInsert_untouched_path T A q
      (M.proposition1218AtomOvComponent T A a) hc path
    exact hq ((stable.mp ⟨a.2, rfl⟩).choose)
  have injective : Set.InjOn inclusion
      {c : M.proposition1218OvComponent T A | c ∉ touching} := by
    intro c hc d _ equal
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    obtain ⟨b, rfl⟩ := Quotient.exists_rep d
    have path : M.proposition1218SameOvComponentWithin T (insert q A)
        ⟨a.1, Finset.mem_insert_of_mem a.2⟩ ⟨b.1, Finset.mem_insert_of_mem b.2⟩ :=
      (M.proposition1218_atomOvComponent_eq_iff T (insert q A) _ _).mp equal
    have stable := ovInsert_untouched_path T A q
      (M.proposition1218AtomOvComponent T A a) hc path
    obtain ⟨_, same⟩ := stable.mp ⟨a.2, rfl⟩
    exact same.symm
  have untouchedBound : (Finset.univ \ touching).card ≤
      ((Finset.univ : Finset (M.proposition1218OvComponent T (insert q A))).erase qclass).card := by
    apply Finset.card_le_card_of_injOn inclusion
    · intro c hc
      exact Finset.mem_erase.mpr
        ⟨away c (Finset.mem_sdiff.mp hc).2, Finset.mem_univ _⟩
    · intro c hc d hd equal
      exact injective (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mp hd).2 equal
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ touching)
  have inserted := Finset.card_erase_add_one (Finset.mem_univ qclass)
  have oldCount : M.proposition1218OvComponentNumber T A =
      (Finset.univ : Finset (M.proposition1218OvComponent T A)).card := by
    simp only [proposition1218OvComponentNumber, Nat.card_eq_fintype_card, Finset.card_univ]
  have newCount : M.proposition1218OvComponentNumber T (insert q A) =
      (Finset.univ : Finset (M.proposition1218OvComponent T (insert q A))).card := by
    simp only [proposition1218OvComponentNumber, Nat.card_eq_fintype_card, Finset.card_univ]
  change M.proposition1218OvComponentNumber T A + 1 ≤
    M.proposition1218OvComponentNumber T (insert q A) + touching.card
  omega

/-- Each touching class has its own non-fixed port at q. Representatives
using the same port belong to the same old class along its intact segment. -/
theorem p1218_ovTouchingComponents_card_le_degree
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (T A : Finset M.Atom) (q : M.Atom) :
    (M.proposition1218OvTouchingComponents T A q).card ≤ M.degreeIn T q := by
  classical
  let touching := M.proposition1218OvTouchingComponents T A q
  have witness (c : ↥touching) :
      ∃ p ∈ M.nonFixedPortsIn T q, ∃ a : M.AtomIn A,
        M.proposition1218AtomOvComponent T A a = c.1 ∧
          M.SegmentIntact T (M.portEdge p) ∧ a.1 ∈ M.segmentAtoms (M.portEdge p) := by
    obtain ⟨a, member, equal⟩ := Finset.mem_image.mp c.2
    have adjacent := (Finset.mem_filter.mp member).2
    obtain ⟨p, atom, intact, onSegment⟩ := M.exists_port_facing_of_ovAdjacentIn adjacent
    have different : a.1 ≠ q := by
      rcases adjacent with ⟨_, _, _, _, ne, _⟩ | ⟨_, _, _, _, ne, _⟩
      · exact ne
      · exact ne.symm
    refine ⟨p, (M.mem_nonFixedPortsIn T q p).mpr ⟨atom, ?_⟩,
      a, equal, intact, onSegment⟩
    exact M.portForm_ne_fixed_of_livePortIn hpath hreg
      ⟨intact, a.1, onSegment, by simpa only [atom] using different⟩
  let assignment (c : ↥touching) : ↥(M.nonFixedPortsIn T q) :=
    ⟨Classical.choose (witness c), (Classical.choose_spec (witness c)).1⟩
  have injective : Function.Injective assignment := by
    intro c d equal
    obtain ⟨a, aClass, intact, aSegment⟩ := (Classical.choose_spec (witness c)).2
    obtain ⟨b, bClass, _, bSegment⟩ := (Classical.choose_spec (witness d)).2
    have portEqual : Classical.choose (witness c) = Classical.choose (witness d) :=
      congrArg Subtype.val equal
    rw [← portEqual] at bSegment
    have same : M.proposition1218AtomOvComponent T A a =
        M.proposition1218AtomOvComponent T A b := by
      by_cases identical : a.1 = b.1
      · exact congrArg (M.proposition1218AtomOvComponent T A) (Subtype.ext identical)
      · apply (M.proposition1218_atomOvComponent_eq_iff T A a b).mpr
        exact Relation.EqvGen.rel _ _
          (M.ovParentIn_or_of_common_segment hpath intact aSegment bSegment identical)
    exact Subtype.ext (aClass.symm.trans (same.trans bClass))
  have bound := Fintype.card_le_of_injective assignment injective
  simpa only [Fintype.card_coe, degreeIn] using bound

/-- Inserting one actual degree-three atom decreases the restricted
ov-component count by at most two, even if it was already in the carrier. -/
theorem p1218_ovComponentNumber_insert_degreeThree
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (T A : Finset M.Atom) (q : M.Atom) (degree : M.degreeIn T q = 3) :
    M.proposition1218OvComponentNumber T A ≤
      M.proposition1218OvComponentNumber T (insert q A) + 2 := by
  classical
  by_cases member : q ∈ A
  · rw [Finset.insert_eq_of_mem member]
    omega
  · have insertion := p1218_ovComponentNumber_insert_le_touching T A q member
    have ports := p1218_ovTouchingComponents_card_le_degree hpath hreg T A q
    omega

/-- Adding any finite set of actual degree-three atoms decreases the
restricted count by at most twice its cardinality, in the same whole state. -/
theorem p1218_ovComponentNumber_union_degreeThree
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (T A B : Finset M.Atom) (degree : ∀ q ∈ B, M.degreeIn T q = 3) :
    M.proposition1218OvComponentNumber T A ≤
      M.proposition1218OvComponentNumber T (A ∪ B) + 2 * B.card := by
  classical
  revert degree
  induction B using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert q B absent ih =>
      intro degree
      have previous := ih (fun b hb => degree b (Finset.mem_insert_of_mem hb))
      have step := p1218_ovComponentNumber_insert_degreeThree hpath hreg T (A ∪ B) q
        (degree q (Finset.mem_insert_self q B))
      rw [Finset.union_insert, Finset.card_insert_of_notMem absent]
      omega

end Boltzmann.Molecule.RawIncidence
