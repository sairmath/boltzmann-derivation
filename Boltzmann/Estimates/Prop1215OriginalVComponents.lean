module

public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# Literal components of Definition 12.14 V

The set V is the union of exactly the original lower components attached
to the target. Its own component type therefore embeds into the original
lower component type, with identical atom sets and precisely that range.
This keeps the printed G component identities available to Option 2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- V components are exactly the attached original lower components,
with a literal equality of their atom membership predicates. -/
theorem q1215_original_V_component_correspondence
    (hbond : M.BondOrientationWellFormed) (D W : Finset M.Atom) :
    let V := M.definition1214V hbond D W
    ∃ components : M.BondComponent V ↪ M.BondComponent D,
      (∀ c a, a ∈ M.componentOfClass V c ↔ a ∈ M.componentOfClass D (components c)) ∧
      (∀ d, (∃ c, components c = d) ↔ (M.udBondsBetween hbond (M.componentOfClass D d) W).Nonempty) := by
  classical
  intro V
  have inside : V ⊆ D := M.ud_definition1214V_subset hbond D W
  have closed {a b : M.AtomIn D} (path : M.SameBondComponentWithin D a b) (ha : a.val ∈ V) : b.val ∈ V := by
    obtain ⟨_, attached⟩ := (M.ud_mem_definition1214V hbond D W a.val).mp ha
    have same : M.atomBondComponent D a = M.atomBondComponent D b :=
      (M.bondComponentMk_eq_iff D a b).mpr path
    apply (M.ud_mem_definition1214V hbond D W b.val).mpr
    refine ⟨b.property, ?_⟩
    change (M.udBondsBetween hbond (M.componentOfClass D (M.atomBondComponent D b)) W).Nonempty
    rw [← same]
    exact attached
  have lift {a b : M.AtomIn D} (path : M.SameBondComponentWithin D a b) :
      ∀ ha : a.val ∈ V, ∃ hb : b.val ∈ V,
        M.SameBondComponentWithin V ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
    induction path with
    | rel a b edge =>
        intro ha
        exact ⟨closed (Relation.EqvGen.rel _ _ edge) ha, Relation.EqvGen.rel _ _ edge⟩
    | refl a => exact fun ha => ⟨ha, Relation.EqvGen.refl _⟩
    | symm a b path ih =>
        intro hb
        have ha := closed (Relation.EqvGen.symm _ _ path) hb
        obtain ⟨_, reverse⟩ := ih ha
        exact ⟨ha, Relation.EqvGen.symm _ _ reverse⟩
    | trans a b c _ _ first last =>
        intro ha
        obtain ⟨hb, firstPath⟩ := first ha
        obtain ⟨hc, lastPath⟩ := last hb
        exact ⟨hc, Relation.EqvGen.trans _ _ _ firstPath lastPath⟩
  have forward {a b : M.AtomIn V} (path : M.SameBondComponentWithin V a b) :
      M.SameBondComponentWithin D ⟨a.val, inside a.property⟩ ⟨b.val, inside b.property⟩ := by
    induction path with
    | rel a b edge => exact Relation.EqvGen.rel _ _ edge
    | refl a => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  let map : M.BondComponent V → M.BondComponent D :=
    Quotient.map (fun a : M.AtomIn V => (⟨a.val, inside a.property⟩ : M.AtomIn D)) (fun _ _ path => forward path)
  have atomMap (a : M.AtomIn V) : map (M.atomBondComponent V a) =
      M.atomBondComponent D ⟨a.val, inside a.property⟩ := rfl
  have injective : Function.Injective map := by
    intro c d equal
    induction c using Quotient.inductionOn with
    | _ a =>
        induction d using Quotient.inductionOn with
        | _ b =>
            apply Quotient.sound
            have path : M.SameBondComponentWithin D ⟨a.val, inside a.property⟩ ⟨b.val, inside b.property⟩ :=
              Quotient.exact equal
            exact (lift path a.property).choose_spec
  let components : M.BondComponent V ↪ M.BondComponent D := ⟨map, injective⟩
  have range (d : M.BondComponent D) : (∃ c, components c = d) ↔
      (M.udBondsBetween hbond (M.componentOfClass D d) W).Nonempty := by
    constructor
    · rintro ⟨c, rfl⟩
      let a : M.AtomIn V := Quotient.out c
      obtain ⟨_, attached⟩ := (M.ud_mem_definition1214V hbond D W a.val).mp a.property
      have same : components c = M.atomBondComponent D ⟨a.val, inside a.property⟩ := by
        change map c = _
        rw [← Quotient.out_eq c]
        exact atomMap a
      rw [same]
      exact attached
    · intro attached
      let a : M.AtomIn D := Quotient.out d
      have member : a.val ∈ V := by
        apply (M.ud_mem_definition1214V hbond D W a.val).mpr
        refine ⟨a.property, ?_⟩
        change (M.udBondsBetween hbond (M.componentOfClass D (M.atomBondComponent D a)) W).Nonempty
        have same : M.atomBondComponent D a = d := Quotient.out_eq d
        rw [same]
        exact attached
      refine ⟨M.atomBondComponent V ⟨a.val, member⟩, ?_⟩
      change map (M.atomBondComponent V ⟨a.val, member⟩) = d
      rw [atomMap]
      exact Quotient.out_eq d
  refine ⟨components, ?_, range⟩
  intro c a
  constructor
  · intro member
    obtain ⟨inV, same⟩ := (M.mem_componentOfClass V c a).mp member
    apply (M.mem_componentOfClass D (components c) a).mpr
    refine ⟨inside inV, ?_⟩
    exact (atomMap ⟨a, inV⟩).symm.trans (congrArg map same)
  · intro member
    obtain ⟨inD, same⟩ := (M.mem_componentOfClass D (components c) a).mp member
    have attached := (range (components c)).mp ⟨c, rfl⟩
    have inV : a ∈ V := by
      apply (M.ud_mem_definition1214V hbond D W a).mpr
      refine ⟨inD, ?_⟩
      change (M.udBondsBetween hbond (M.componentOfClass D (M.atomBondComponent D ⟨a, inD⟩)) W).Nonempty
      rw [same]
      exact attached
    apply (M.mem_componentOfClass V c a).mpr
    refine ⟨inV, injective ?_⟩
    exact (atomMap ⟨a, inV⟩).trans same

end Boltzmann.HardSphere
