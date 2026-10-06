module

public import Boltzmann.Molecule.Cutting.ToyCutLayerPortBounds
public import Boltzmann.Molecule.Cutting.ToyComponentCarriers
public import Boltzmann.Molecule.Cutting.ToyThreeCompOne
public import Boltzmann.Molecule.Cutting.ToyPlusInvariant
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph

/-!
# Full components of an actual fixed cut output

Remark 10.6, printed pages 98--99, excludes new full components in the
fixed remainder of a free cut. The actual port decoder detects every new
fixed boundary: a degree-four output atom has no such boundary and its
original atom also has degree four. Full output component atoms therefore
decode to whole original components. Counts below use the existing raw
component filter and follow from the explicit original-atom map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A degree-four atom in the actual fixed output has neither a cut
boundary nor an inherited fixed end at any of its original ports. -/
theorem toyCutFixed_four_original_port (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (a : (data.toyCutOutput hdata A false).incidence.Atom)
    (hfour : (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4)
    (p : data.incidence.Port)
    (hpa : data.incidence.portAtom p = (data.toyCutOutputAtoms hdata A false a).val) :
    ¬ data.incidence.ToyCutCrosses A (data.incidence.portEdge p) ∧
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed := by
  let output := data.toyCutOutput hdata A false
  let atoms := data.toyCutOutputAtoms hdata A false
  let ports := data.toyCutOutputPorts hdata A false
  have hpSide : decide (data.incidence.portAtom p ∈ A) = false := by
    rw [hpa]
    exact (atoms a).property
  let q := ports.symm ⟨p, hpSide⟩
  have hq : (ports q).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
  have hqa : output.incidence.portAtom q = a := by
    apply atoms.injective
    apply Subtype.ext
    exact (data.toyCutOutput_port_incidence hdata A false q).1.trans
      ((congrArg data.incidence.portAtom hq).trans hpa)
  have hnot := output.incidence.toy_port_ne_fixed_of_degree_four
    (data.toyCutOutput_wellFormed hdata A false).atomsHaveTwoTopPorts
    (data.toyCutOutput_wellFormed hdata A false).atomsHaveTwoBottomPorts hfour hqa
  rw [RawIncidence.portForm_univ, data.toyCutOutput_port_edgeForm hdata A false q] at hnot
  change (if data.incidence.ToyCutCrosses A
      (data.incidence.portEdge (ports q).val) then .nonemptyEnd .fixed
    else data.incidence.edgeForm (data.incidence.portEdge (ports q).val)) ≠ _ at hnot
  rw [hq] at hnot
  have hcross : ¬ data.incidence.ToyCutCrosses A (data.incidence.portEdge p) := by
    intro hc
    exact hnot (ite_eq_left hc)
  exact ⟨hcross, by simpa only [ite_eq_right hcross] using hnot⟩

/-- Fullness at an actual fixed-output atom implies degree four at its
literal original atom, rather than at a cardinality-matched replacement. -/
theorem toyCutFixed_four_original (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (a : (data.toyCutOutput hdata A false).incidence.Atom)
    (hfour : (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4) :
    data.incidence.degreeIn Finset.univ (data.toyCutOutputAtoms hdata A false a).val = 4 := by
  have hempty : data.incidence.fixedPortsIn Finset.univ
      (data.toyCutOutputAtoms hdata A false a).val = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hpa, hpform⟩ := (data.incidence.mem_fixedPortsIn _ _ p).mp hp
    rw [RawIncidence.portForm_univ] at hpform
    exact (data.toyCutFixed_four_original_port hdata A a hfour p hpa).2 hpform
  simpa only [hempty, Finset.card_empty, Nat.add_zero] using
    data.incidence.degreeIn_add_card_fixedPortsIn hdata.atomsHaveTwoTopPorts
      hdata.atomsHaveTwoBottomPorts Finset.univ
      (data.toyCutOutputAtoms hdata A false a).val

/-- Every original bond neighbor of a full fixed-output atom is still
outside the free cut. A neighbor in the free cut would create a fixed port. -/
theorem toyCutFixed_four_neighbor_not_mem (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (a : (data.toyCutOutput hdata A false).incidence.Atom)
    (hfour : (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4)
    (b : data.incidence.Atom)
    (hab : data.incidence.BondAdjacent (data.toyCutOutputAtoms hdata A false a).val b) :
    b ∉ A := by
  let M := data.incidence
  let original := (data.toyCutOutputAtoms hdata A false a).val
  have horiginal : original ∉ A := by
    exact of_decide_eq_false (data.toyCutOutputAtoms hdata A false a).property
  have endpoints : ∃ p q : M.Port, M.portAtom p = original ∧
      M.portAtom q = b ∧ M.portEdge p = M.portEdge q := by
    rcases hab with ⟨edge, _, hp, hq⟩ | ⟨edge, _, hq, hp⟩
    · obtain ⟨p, hpa, _, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hp
      obtain ⟨q, hqa, _, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hq
      exact ⟨p, q, hpa, hqa, hpe.trans hqe.symm⟩
    · obtain ⟨p, hpa, _, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hp
      obtain ⟨q, hqa, _, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hq
      exact ⟨p, q, hpa, hqa, hpe.trans hqe.symm⟩
  obtain ⟨p, q, hpa, hqa, hpq⟩ := endpoints
  intro hb
  apply (data.toyCutFixed_four_original_port hdata A a hfour p hpa).1
  exact ⟨⟨q, hpq.symm, hqa.symm ▸ hb⟩, ⟨p, rfl, hpa.symm ▸ horiginal⟩⟩

private theorem fixed_bond_adjacent (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (a b : (data.toyCutOutput hdata A false).incidence.Atom) :
    (data.toyCutOutput hdata A false).incidence.BondAdjacent a b ↔
      data.incidence.BondAdjacent (data.toyCutOutputAtoms hdata A false a).val
        (data.toyCutOutputAtoms hdata A false b).val :=
  (data.toyCutOutput_parent hdata A false a b).or
    (data.toyCutOutput_parent hdata A false b a)

/-- The atom decoder induces the actual ambient component map. This map
may merge non-full output components; injectivity is proved only on full ones. -/
def toyCutFixedComponentOriginal (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) :
    (data.toyCutOutput hdata A false).incidence.BondComponent Finset.univ →
      data.incidence.BondComponent Finset.univ :=
  Quotient.lift (fun a => data.incidence.atomBondComponent Finset.univ
    ⟨(data.toyCutOutputAtoms hdata A false a.val).val, Finset.mem_univ _⟩)
    (by
      intro a b hab
      apply (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
      induction hab with
      | rel a b hab =>
          exact Relation.EqvGen.rel _ _ ((fixed_bond_adjacent data hdata A a.val b.val).mp hab)
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂)

/-- The ambient component map reads the literal decoded atom. -/
@[simp] theorem toyCutFixedComponentOriginal_atom (data : MoleculeData)
    (hdata : data.WellFormed) (A : Finset data.incidence.Atom)
    (a : (data.toyCutOutput hdata A false).incidence.AtomIn Finset.univ) :
    data.toyCutFixedComponentOriginal hdata A
      ((data.toyCutOutput hdata A false).incidence.atomBondComponent Finset.univ a) =
      data.incidence.atomBondComponent Finset.univ
        ⟨(data.toyCutOutputAtoms hdata A false a.val).val, Finset.mem_univ _⟩ := rfl

/-- A full actual fixed component's decoded atoms are closed under every
original bond neighbor. The no-new-fixed-end argument excludes the cut side. -/
theorem toyCutFixed_full_component_closed (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (c : (data.toyCutOutput hdata A false).incidence.BondComponent Finset.univ)
    (hfull : ∀ a ∈ (data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms
      Finset.univ c, (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4) :
    ∀ a ∈ ((data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms Finset.univ c).image
      (fun a => (data.toyCutOutputAtoms hdata A false a).val),
      ∀ b, data.incidence.BondAdjacent a b →
        b ∈ ((data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms Finset.univ c).image
          (fun a => (data.toyCutOutputAtoms hdata A false a).val) := by
  let N := (data.toyCutOutput hdata A false).incidence
  let atoms := data.toyCutOutputAtoms hdata A false
  intro a ha b hab
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
  have hb := data.toyCutFixed_four_neighbor_not_mem hdata A n (hfull n hn) b hab
  let m := atoms.symm ⟨b, by exact decide_eq_false hb⟩
  have hm : (atoms m).val = b := congrArg Subtype.val (atoms.apply_symm_apply _)
  have hnm : N.BondAdjacent n m := by
    apply (fixed_bond_adjacent data hdata A n m).mpr
    change data.incidence.BondAdjacent (atoms n).val (atoms m).val
    rw [hm]
    exact hab
  exact Finset.mem_image.mpr
    ⟨m, N.toyBondComponentAtoms_closed Finset.univ c hn (Finset.mem_univ _) hnm, hm⟩

/-- The decoded atom set of a full fixed-output component is exactly the
whole original component reached by its actual quotient map. -/
theorem toyCutFixed_full_component_atoms (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (c : (data.toyCutOutput hdata A false).incidence.BondComponent Finset.univ)
    (hfull : ∀ a ∈ (data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms
      Finset.univ c, (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4) :
    ((data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms Finset.univ c).image
      (fun a => (data.toyCutOutputAtoms hdata A false a).val) =
      data.incidence.toyBondComponentAtoms Finset.univ
        (data.toyCutFixedComponentOriginal hdata A c) := by
  let M := data.incidence
  let N := (data.toyCutOutput hdata A false).incidence
  let atoms := data.toyCutOutputAtoms hdata A false
  let decode := fun a : N.Atom => (atoms a).val
  let f := data.toyCutFixedComponentOriginal hdata A
  have hclosed := data.toyCutFixed_full_component_closed hdata A c hfull
  let representative : N.AtomIn Finset.univ := Quotient.out c
  have hrep : N.atomBondComponent Finset.univ representative = c := Quotient.out_eq c
  have hrepMem : representative.val ∈ N.toyBondComponentAtoms Finset.univ c :=
    (N.toy_mem_bondComponentAtoms Finset.univ c representative).mpr hrep
  have hmap : M.atomBondComponent Finset.univ
      ⟨decode representative.val, Finset.mem_univ _⟩ = f c := congrArg f hrep
  ext a
  constructor
  · intro ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    apply (M.toy_mem_bondComponentAtoms Finset.univ (f c) ⟨decode n, Finset.mem_univ _⟩).mpr
    exact congrArg f ((N.toy_mem_bondComponentAtoms Finset.univ c
      ⟨n, Finset.mem_univ _⟩).mp hn)
  · intro ha
    have hcomponent := (M.toy_mem_bondComponentAtoms Finset.univ (f c)
      ⟨a, Finset.mem_univ _⟩).mp ha
    have hpath := (M.bondComponentMk_eq_iff Finset.univ _ _).mp
      (hcomponent.trans hmap.symm)
    exact (M.toy_sameBondComponent_closed_membership
      (fun x hx y _ hxy => hclosed x hx y hxy) hpath).mpr
        (Finset.mem_image.mpr ⟨representative.val, hrepMem, rfl⟩)

/-- The component reached by a full actual fixed-output component is full
at every original atom, as required by Remark 10.6. -/
theorem toyCutFixed_full_component_original_full (data : MoleculeData)
    (hdata : data.WellFormed) (A : Finset data.incidence.Atom)
    (c : (data.toyCutOutput hdata A false).incidence.BondComponent Finset.univ)
    (hfull : ∀ a ∈ (data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms
      Finset.univ c, (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4) :
    ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ
      (data.toyCutFixedComponentOriginal hdata A c),
      data.incidence.degreeIn Finset.univ a = 4 := by
  intro a ha
  rw [← data.toyCutFixed_full_component_atoms hdata A c hfull] at ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
  exact data.toyCutFixed_four_original hdata A n (hfull n hn)

/-- Distinct full actual fixed components cannot map to the same original
component. No such assertion is made for arbitrary fixed components. -/
theorem toyCutFixedComponentOriginal_injective_on_full (data : MoleculeData)
    (hdata : data.WellFormed) (A : Finset data.incidence.Atom)
    (c e : (data.toyCutOutput hdata A false).incidence.BondComponent Finset.univ)
    (hc : ∀ a ∈ (data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms
      Finset.univ c, (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4)
    (he : ∀ a ∈ (data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms
      Finset.univ e, (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4)
    (hmap : data.toyCutFixedComponentOriginal hdata A c =
      data.toyCutFixedComponentOriginal hdata A e) : c = e := by
  let N := (data.toyCutOutput hdata A false).incidence
  let atoms := data.toyCutOutputAtoms hdata A false
  have hdecode : Function.Injective (fun a : N.Atom => (atoms a).val) :=
    fun _ _ h => atoms.injective (Subtype.ext h)
  have hcarr : N.toyBondComponentAtoms Finset.univ c =
      N.toyBondComponentAtoms Finset.univ e := by
    apply Finset.image_injective hdecode
    rw [data.toyCutFixed_full_component_atoms hdata A c hc,
      data.toyCutFixed_full_component_atoms hdata A e he, hmap]
  let representative : N.AtomIn Finset.univ := Quotient.out c
  have hrep : N.atomBondComponent Finset.univ representative = c := Quotient.out_eq c
  have hmem := (N.toy_mem_bondComponentAtoms Finset.univ c representative).mpr hrep
  rw [hcarr] at hmem
  exact hrep.symm.trans ((N.toy_mem_bondComponentAtoms Finset.univ e representative).mp hmem)

/-- Count only the existing raw-filter full atom components. The bound is
induced by the proved original-atom quotient map and its restricted injection. -/
theorem toyCutFixed_full_components_card_le (data : MoleculeData)
    (hdata : data.WellFormed) (A : Finset data.incidence.Atom) :
    let N := (data.toyCutOutput hdata A false).incidence
    ((Finset.univ : Finset (N.BondComponent Finset.univ)).filter fun c =>
      ∀ a ∈ N.toyBondComponentAtoms Finset.univ c, N.degreeIn Finset.univ a = 4).card ≤
    ((Finset.univ : Finset (data.incidence.BondComponent Finset.univ)).filter fun c =>
      ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
        data.incidence.degreeIn Finset.univ a = 4).card := by
  dsimp only
  apply Finset.card_le_card_of_injOn (data.toyCutFixedComponentOriginal hdata A)
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      data.toyCutFixed_full_component_original_full hdata A c (Finset.mem_filter.mp hc).2⟩
  · intro c hc e he hmap
    exact data.toyCutFixedComponentOriginal_injective_on_full hdata A c e
      (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp he).2 hmap

/-- The same raw-filter bound iterates through the saved fixed remainder
of a second cut, without asserting a bound for all remaining components. -/
theorem toyCutSecondFixed_full_components_card_le (data : MoleculeData)
    (hdata : data.WellFormed) (A B : Finset data.incidence.Atom) :
    let N := (data.toyCutSecondOutput hdata A B false).incidence
    ((Finset.univ : Finset (N.BondComponent Finset.univ)).filter fun c =>
      ∀ a ∈ N.toyBondComponentAtoms Finset.univ c, N.degreeIn Finset.univ a = 4).card ≤
    ((Finset.univ : Finset (data.incidence.BondComponent Finset.univ)).filter fun c =>
      ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
        data.incidence.degreeIn Finset.univ a = 4).card :=
  ((data.toyCutOutput hdata A false).toyCutFixed_full_components_card_le
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B)).trans
      (data.toyCutFixed_full_components_card_le hdata A)

end
end Boltzmann.Molecule.MoleculeData
