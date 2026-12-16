module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectMerge

/-!
# The initial SELECT family of restricted ov-components

Each initial part is the set of atoms in one actual current-state
ov-component of the selected carrier. Paths are restricted to that part
by following the defining equivalence closure. The resulting finite
family is disjoint, covers the carrier exactly, and has exactly the
carrier's restricted ov-component count, including for the empty carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual component of a selected atom, as a finite part of its carrier. -/
noncomputable def proposition1218StageThreeSelectInitialPart (M : RawIncidence)
    (S A : Finset M.Atom) (a : M.AtomIn A) : Finset M.Atom := by
  classical
  exact A.filter fun b => ∃ hb : b ∈ A,
    M.proposition1218SameOvComponentWithin S A a ⟨b, hb⟩

/-- All actual restricted components, with equal parts identified by the image. -/
noncomputable def proposition1218StageThreeSelectInitialFamily (M : RawIncidence)
    (S A : Finset M.Atom) : Finset (Finset M.Atom) := by
  classical
  exact (Finset.univ : Finset (M.AtomIn A)).image
    (M.proposition1218StageThreeSelectInitialPart S A)

/-- Membership records a path inside the original selected carrier. -/
theorem p1218_selectInitialPart_mem (S A : Finset M.Atom)
    (a : M.AtomIn A) (b : M.Atom) :
    b ∈ M.proposition1218StageThreeSelectInitialPart S A a ↔
      ∃ hb : b ∈ A, M.proposition1218SameOvComponentWithin S A a ⟨b, hb⟩ := by
  classical
  unfold proposition1218StageThreeSelectInitialPart
  constructor
  · intro member
    exact (Finset.mem_filter.mp member).2
  · rintro ⟨hb, same⟩
    exact Finset.mem_filter.mpr ⟨hb, ⟨hb, same⟩⟩

/-- A component is connected with every path vertex restricted to the part itself. -/
theorem p1218_selectInitialPart_connected (S A : Finset M.Atom)
    (a : M.AtomIn A) :
    ∀ x y : M.AtomIn (M.proposition1218StageThreeSelectInitialPart S A a),
      M.proposition1218SameOvComponentWithin S
        (M.proposition1218StageThreeSelectInitialPart S A a) x y := by
  classical
  let P := M.proposition1218StageThreeSelectInitialPart S A a
  have anchor {b : M.AtomIn A} (hb : b.1 ∈ P) :
      M.proposition1218SameOvComponentWithin S A a b := by
    obtain ⟨_, same⟩ := (p1218_selectInitialPart_mem S A a b.1).mp hb
    exact same
  have restrict {x y : M.AtomIn A}
      (same : M.proposition1218SameOvComponentWithin S A x y)
      (hx : x.1 ∈ P) (hy : y.1 ∈ P) :
      M.proposition1218SameOvComponentWithin S P ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    revert hx hy
    induction same with
    | rel x y adjacent =>
        intro hx hy
        exact Relation.EqvGen.rel _ _ adjacent
    | refl x =>
        intro hx hy
        exact Relation.EqvGen.refl _
    | symm _ _ _ ih =>
        intro hx hy
        exact Relation.EqvGen.symm _ _ (ih hy hx)
    | trans x y z first _ ih₁ ih₂ =>
        intro hx hz
        have hy : y.1 ∈ P := (p1218_selectInitialPart_mem S A a y.1).mpr
          ⟨y.2, Relation.EqvGen.trans _ _ _ (anchor hx) first⟩
        exact Relation.EqvGen.trans _ _ _ (ih₁ hx hy) (ih₂ hy hz)
  intro x y
  obtain ⟨hx, ax⟩ := (p1218_selectInitialPart_mem S A a x.1).mp x.2
  obtain ⟨hy, ay⟩ := (p1218_selectInitialPart_mem S A a y.1).mp y.2
  exact restrict (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ax) ay)
    x.2 y.2

/-- Two chosen atoms give the same part exactly when their restricted classes agree. -/
theorem p1218_selectInitialPart_eq_iff (S A : Finset M.Atom)
    (a b : M.AtomIn A) :
    M.proposition1218StageThreeSelectInitialPart S A a =
        M.proposition1218StageThreeSelectInitialPart S A b ↔
      M.proposition1218SameOvComponentWithin S A a b := by
  classical
  constructor
  · intro equal
    have member : b.1 ∈ M.proposition1218StageThreeSelectInitialPart S A b :=
      (p1218_selectInitialPart_mem S A b b.1).mpr ⟨b.2, Relation.EqvGen.refl _⟩
    rw [← equal] at member
    obtain ⟨_, same⟩ := (p1218_selectInitialPart_mem S A a b.1).mp member
    exact same
  · intro same
    ext x
    constructor
    · intro member
      obtain ⟨hx, ax⟩ := (p1218_selectInitialPart_mem S A a x).mp member
      exact (p1218_selectInitialPart_mem S A b x).mpr
        ⟨hx, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ same) ax⟩
    · intro member
      obtain ⟨hx, bx⟩ := (p1218_selectInitialPart_mem S A b x).mp member
      exact (p1218_selectInitialPart_mem S A a x).mpr
        ⟨hx, Relation.EqvGen.trans _ _ _ same bx⟩

/-- Restricted components form the required nonempty disjoint connected family. -/
theorem p1218_selectInitialFamily_family (S L A : Finset M.Atom) (hAL : A ⊆ L) :
    M.proposition1218StageThreeSelectFamily S L
      (M.proposition1218StageThreeSelectInitialFamily S A) := by
  classical
  constructor
  · intro P member
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp member
    refine ⟨?_, ?_, p1218_selectInitialPart_connected S A a⟩
    · exact ⟨a.1, (p1218_selectInitialPart_mem S A a a.1).mpr
        ⟨a.2, Relation.EqvGen.refl _⟩⟩
    · intro x hx
      obtain ⟨hxA, _⟩ := (p1218_selectInitialPart_mem S A a x).mp hx
      exact hAL hxA
  · intro P hP Q hQ different
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hQ
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_, ax⟩ := (p1218_selectInitialPart_mem S A a x).mp hx
    obtain ⟨_, bx⟩ := (p1218_selectInitialPart_mem S A b x).mp hy
    exact different ((p1218_selectInitialPart_eq_iff S A a b).mpr
      (Relation.EqvGen.trans _ _ _ ax (Relation.EqvGen.symm _ _ bx)))

/-- The initial component family covers exactly the selected carrier. -/
theorem p1218_selectInitialFamily_union (S A : Finset M.Atom) :
    (M.proposition1218StageThreeSelectInitialFamily S A).biUnion id = A := by
  classical
  ext x
  constructor
  · intro member
    obtain ⟨P, hP, hx⟩ := Finset.mem_biUnion.mp member
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hxA, _⟩ := (p1218_selectInitialPart_mem S A a x).mp hx
    exact hxA
  · intro hx
    let a : M.AtomIn A := ⟨x, hx⟩
    exact Finset.mem_biUnion.mpr
      ⟨M.proposition1218StageThreeSelectInitialPart S A a,
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        (p1218_selectInitialPart_mem S A a x).mpr ⟨hx, Relation.EqvGen.refl _⟩⟩

/-- Realizing the restricted quotient as its actual finite parts preserves its count. -/
theorem p1218_selectInitialFamily_card (S A : Finset M.Atom) :
    (M.proposition1218StageThreeSelectInitialFamily S A).card =
      M.proposition1218OvComponentNumber S A := by
  classical
  let F := M.proposition1218StageThreeSelectInitialFamily S A
  let f : M.proposition1218OvComponent S A → {P : Finset M.Atom // P ∈ F} :=
    Quotient.lift
      (fun a => ⟨M.proposition1218StageThreeSelectInitialPart S A a,
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
      (by
        intro a b same
        apply Subtype.ext
        exact (p1218_selectInitialPart_eq_iff S A a b).mpr same)
  have injective : Function.Injective f := by
    intro x y equal
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    apply Quotient.sound
    exact (p1218_selectInitialPart_eq_iff S A a b).mp (congrArg Subtype.val equal)
  have surjective : Function.Surjective f := by
    intro P
    obtain ⟨a, _, equal⟩ := Finset.mem_image.mp P.2
    refine ⟨M.proposition1218AtomOvComponent S A a, ?_⟩
    apply Subtype.ext
    exact equal
  have count := Nat.card_congr (Equiv.ofBijective f ⟨injective, surjective⟩)
  have parts : Nat.card {P : Finset M.Atom // P ∈ F} = F.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe F
  rw [parts] at count
  exact count.symm

end Boltzmann.Molecule.RawIncidence
