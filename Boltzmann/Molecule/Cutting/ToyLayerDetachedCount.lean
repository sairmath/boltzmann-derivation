module

public import Boltzmann.Molecule.Cutting.ToyLayerRoots
public import Boltzmann.Molecule.Cutting.ToyThreeCompOne

/-!
# Original lower components without a bond to the upper slab

Each such original component is closed inside the selected slab. The exact
source root-path theorem supplies an original upper crossing line meeting
it, and line-path connectivity makes these chosen lines distinct for distinct
components. The resulting count can pay for actual component cuts; it does
not change the original counted-line carrier in Proposition 11.24.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

private theorem closed_membership (M : RawIncidence) {S A : Finset M.Atom}
    (hclosed : ∀ a ∈ A, ∀ b ∈ S, M.BondAdjacent a b → b ∈ A)
    {a b : M.AtomIn S} (hpath : M.SameBondComponentWithin S a b) :
    a.val ∈ A ↔ b.val ∈ A := by
  induction hpath with
  | rel a b hab => exact ⟨fun ha => hclosed _ ha _ b.property hab,
      fun hb => hclosed _ hb _ a.property (M.bondAdjacent_symm hab)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Any family of original lower-layer components with no bond to the
selected upper slab has at most the original upper crossing count. The
witness map uses actual original root lines and component memberships.
No forest, fullness, NoTwo or upper-atom-incidence premise is needed. -/
theorem toy_detached_lower_components_card_le_crossingCount (data : MoleculeData)
    (hdata : data.WellFormed)
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val)
    (components : Finset (data.LayerComponent lower))
    (hdetached : ∀ c ∈ components,
      ∀ a ∈ data.incidence.toyBondComponentAtoms (data.layers.atomsAt lower) c,
      ∀ b ∈ data.layers.toyUpperAtoms lower upper, ¬ data.incidence.BondAdjacent a b) :
    components.card ≤ data.layers.toyCrossingCount upper := by
  classical
  let M := data.incidence
  let S := data.layers.toySelectedAtoms lower upper
  let D := data.layers.atomsAt lower
  have hDS : D ⊆ S := by
    intro a ha
    have hla := (data.layers.mem_atomsAt lower a).mp ha
    exact (data.layers.mem_toySelectedAtoms lower upper a).mpr (by rw [hla]; exact ⟨le_rfl, horder⟩)
  have hconvex : ∀ first last middle : M.Atom, first ∈ S → last ∈ S →
      (data.layers.atomLayer first).val ≤ (data.layers.atomLayer middle).val →
      (data.layers.atomLayer middle).val ≤ (data.layers.atomLayer last).val → middle ∈ S := by
    intro first last middle hfirst hlast hlo hhi
    exact (data.layers.mem_toySelectedAtoms lower upper middle).mpr
      ⟨((data.layers.mem_toySelectedAtoms lower upper first).mp hfirst).1.trans hlo,
        hhi.trans ((data.layers.mem_toySelectedAtoms lower upper last).mp hlast).2⟩
  have hclosed (c : ↥components) : ∀ a ∈ M.toyBondComponentAtoms D c.val,
      ∀ b ∈ S, M.BondAdjacent a b → b ∈ M.toyBondComponentAtoms D c.val := by
    intro a ha b hb hab
    have hb' : b ∈ data.layers.toyUpperAtoms lower upper ∪ D := by
      rwa [← data.layers.toySelectedAtoms_eq_upper_union_lower lower upper horder]
    rcases Finset.mem_union.mp hb' with hbU | hbD
    · exact (hdetached c.val c.property a ha b hbU hab).elim
    · exact M.toyBondComponentAtoms_closed D c.val ha hbD hab
  have coverage (c : ↥components) :
      ∃ line ∈ data.layers.linesCrossingAt upper,
        ∃ atom : M.AtomIn D, atom.val ∈ M.toyBondComponentAtoms D c.val ∧
          M.AtomOnLine atom.val line := by
    let start : M.AtomIn D := Quotient.out c.val
    have hstart : start.val ∈ M.toyBondComponentAtoms D c.val :=
      (M.toy_mem_bondComponentAtoms D c.val start).mpr (Quotient.out_eq c.val)
    have hstartLayer : data.layers.atomLayer start.val = lower :=
      (data.layers.mem_atomsAt lower start.val).mp start.property
    obtain ⟨line, hline, other, honline, hsame⟩ := data.toy_interval_root_path hdata hclauses S
      hconvex upper ⟨start.val, hDS start.property⟩ (by rw [hstartLayer]; exact horder) (by
        intro layer hlo hhi a ha
        have hla := (data.layers.mem_atomsAt layer a).mp ha
        apply (data.layers.mem_toySelectedAtoms lower upper a).mpr
        rw [hla]
        rw [hstartLayer] at hlo
        exact ⟨hlo, hhi⟩)
    have hother := (closed_membership M (hclosed c) hsame).mp hstart
    exact ⟨line, hline, ⟨other.val, M.toyBondComponentAtoms_subset D c.val hother⟩, hother, honline⟩
  let witness : ↥components → ↥(data.layers.linesCrossingAt upper) := fun c =>
    ⟨Classical.choose (coverage c), (Classical.choose_spec (coverage c)).1⟩
  have hinjective : Function.Injective witness := by
    intro c d heq
    obtain ⟨a, hac, haline⟩ := (Classical.choose_spec (coverage c)).2
    obtain ⟨b, hbd, hbline⟩ := (Classical.choose_spec (coverage d)).2
    have hline : (witness c).val = (witness d).val := congrArg Subtype.val heq
    have hsame := data.layers.toy_sameLine_connected_of_layer_convex
      hdata.layerWellFormed hdata.linePathWellFormed S hconvex (witness c).val
      ⟨a.val, hDS a.property⟩ ⟨b.val, hDS b.property⟩ haline (hline ▸ hbline)
    have hbc := (closed_membership M (hclosed c) hsame).mp hac
    have heqc := (M.toy_mem_bondComponentAtoms D c.val b).mp hbc
    have heqd := (M.toy_mem_bondComponentAtoms D d.val b).mp hbd
    exact Subtype.ext (heqc.symm.trans heqd)
  have hcard := Fintype.card_le_of_injective witness hinjective
  simpa only [Fintype.card_coe, LayerData.toyCrossingCount] using hcard

end Boltzmann.Molecule.MoleculeData
