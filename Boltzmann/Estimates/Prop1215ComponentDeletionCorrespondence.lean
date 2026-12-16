module

public import Boltzmann.Molecule.Cutting.Section122
public import Boltzmann.Molecule.Cutting.Definition128

/-!
# Removing one whole component preserves every other component

The induced region after deleting a component embeds into the original
component quotient. Its range is exactly the other component classes,
and the member sets are literally equal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Deleting one entire component removes precisely that quotient class.
No splitting or merging of the other original components is possible. -/
theorem q1215_component_sdiff_correspondence
    (D : Finset M.Atom) (removed : M.BondComponent D) :
    let K := D \ M.componentOfClass D removed
    ∃ components : M.BondComponent K ↪ M.BondComponent D,
      (∀ c a, a ∈ M.componentOfClass K c ↔ a ∈ M.componentOfClass D (components c)) ∧
      (∀ d, (∃ c, components c = d) ↔ d ≠ removed) := by
  classical
  intro K
  have inside : K ⊆ D := Finset.sdiff_subset
  have closed {a b : M.AtomIn D} (path : M.SameBondComponentWithin D a b) (ha : a.val ∈ K) : b.val ∈ K := by
    refine Finset.mem_sdiff.mpr ⟨b.property, ?_⟩
    intro member
    have bEqual := (M.lemma127_mem_componentOfClass_iff D removed b).mp member
    have aEqual := ((M.bondComponentMk_eq_iff D a b).mpr path).trans bEqual
    exact (Finset.mem_sdiff.mp ha).2 ((M.lemma127_mem_componentOfClass_iff D removed a).mpr aEqual)
  have lift {a b : M.AtomIn D} (path : M.SameBondComponentWithin D a b) :
      ∀ ha : a.val ∈ K, ∃ hb : b.val ∈ K,
        M.SameBondComponentWithin K ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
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
  have forward {a b : M.AtomIn K} (path : M.SameBondComponentWithin K a b) :
      M.SameBondComponentWithin D ⟨a.val, inside a.property⟩ ⟨b.val, inside b.property⟩ := by
    induction path with
    | rel a b edge => exact Relation.EqvGen.rel _ _ edge
    | refl a => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  let map : M.BondComponent K → M.BondComponent D :=
    Quotient.map (fun a : M.AtomIn K => (⟨a.val, inside a.property⟩ : M.AtomIn D)) (fun _ _ path => forward path)
  have atomMap (a : M.AtomIn K) : map (M.atomBondComponent K a) =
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
  let components : M.BondComponent K ↪ M.BondComponent D := ⟨map, injective⟩
  have range (d : M.BondComponent D) : (∃ c, components c = d) ↔ d ≠ removed := by
    constructor
    · rintro ⟨c, rfl⟩ equal
      let a : M.AtomIn K := Quotient.out c
      have same : components c = M.atomBondComponent D ⟨a.val, inside a.property⟩ := by
        change map c = _
        rw [← Quotient.out_eq c]
        exact atomMap a
      exact (Finset.mem_sdiff.mp a.property).2
        ((M.mem_componentOfClass D removed a.val).mpr ⟨inside a.property, same.symm.trans equal⟩)
    · intro different
      let a : M.AtomIn D := Quotient.out d
      have same : M.atomBondComponent D a = d := Quotient.out_eq d
      have member : a.val ∈ K := by
        refine Finset.mem_sdiff.mpr ⟨a.property, ?_⟩
        intro inRemoved
        exact different (same.symm.trans ((M.lemma127_mem_componentOfClass_iff D removed a).mp inRemoved))
      refine ⟨M.atomBondComponent K ⟨a.val, member⟩, ?_⟩
      change map (M.atomBondComponent K ⟨a.val, member⟩) = d
      rw [atomMap]
      exact same
  refine ⟨components, ?_, range⟩
  intro c a
  constructor
  · intro member
    obtain ⟨inK, same⟩ := (M.mem_componentOfClass K c a).mp member
    apply (M.mem_componentOfClass D (components c) a).mpr
    refine ⟨inside inK, ?_⟩
    exact (atomMap ⟨a, inK⟩).symm.trans (congrArg map same)
  · intro member
    obtain ⟨inD, same⟩ := (M.mem_componentOfClass D (components c) a).mp member
    have different := (range (components c)).mp ⟨c, rfl⟩
    have inK : a ∈ K := by
      refine Finset.mem_sdiff.mpr ⟨inD, ?_⟩
      intro inRemoved
      exact different (same.symm.trans ((M.mem_componentOfClass D removed a).mp inRemoved).choose_spec)
    apply (M.mem_componentOfClass K c a).mpr
    refine ⟨inK, injective ?_⟩
    exact (atomMap ⟨a, inK⟩).trans same

/-- Any component property loses exactly the indicator of the removed
component. The proof uses the literal remaining-component bijection. -/
theorem q1215_component_sdiff_filtered_count
    (D : Finset M.Atom) (removed : M.BondComponent D) (P : Finset M.Atom → Prop) :
    (Finset.univ.filter (fun c : M.BondComponent D => P (M.componentOfClass D c))).card =
      (Finset.univ.filter (fun c : M.BondComponent (D \ M.componentOfClass D removed) =>
        P (M.componentOfClass (D \ M.componentOfClass D removed) c))).card +
          if P (M.componentOfClass D removed) then 1 else 0 := by
  classical
  let K := D \ M.componentOfClass D removed
  let S := Finset.univ.filter (fun c : M.BondComponent D => P (M.componentOfClass D c))
  obtain ⟨components, members, range⟩ := q1215_component_sdiff_correspondence D removed
  have componentEq (c : M.BondComponent K) :
      M.componentOfClass K c = M.componentOfClass D (components c) := Finset.ext (members c)
  have count : (Finset.univ.filter (fun c : M.BondComponent K => P (M.componentOfClass K c))).card =
      (S.erase removed).card := by
    refine Finset.card_bij (fun c _ => components c) ?_ ?_ ?_
    · intro c member
      refine Finset.mem_erase.mpr ⟨(range (components c)).mp ⟨c, rfl⟩, ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← componentEq c]
      exact (Finset.mem_filter.mp member).2
    · intro c _ d _ equal
      exact components.injective equal
    · intro d member
      obtain ⟨different, belongs⟩ := Finset.mem_erase.mp member
      obtain ⟨c, same⟩ := (range d).mpr different
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, same⟩
      rw [componentEq c, same]
      exact (Finset.mem_filter.mp belongs).2
  change S.card = _ + _
  rw [count]
  by_cases chosen : P (M.componentOfClass D removed)
  · rw [ite_eq_left chosen]
    have member : removed ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, chosen⟩
    exact (Finset.card_erase_add_one member).symm
  · rw [ite_eq_right chosen, Nat.add_zero, Finset.erase_eq_of_notMem]
    exact fun member => chosen (Finset.mem_filter.mp member).2

end Boltzmann.HardSphere
