module

public import Boltzmann.Estimates.Prop1217OriginalPrimitivePairComponent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Partition the actual oriented primitive family by original
restricted-layer components. Both endpoints stay in their named carrier,
and the finite pair count is exact. -/
theorem q1217_original_pair_family_components
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (family : Finset (data.incidence.Atom × data.incidence.Atom))
    (onLayer : ∀ pr ∈ family, data.layers.atomLayer pr.1 = layer)
    (primitive : ∀ pr ∈ family, data.incidence.PrimitivePair data.layers pr.1 pr.2) :
    ∃ selected : Finset (data.incidence.BondComponent (data.layers.atomsAt layer)),
      ∃ fiber : data.incidence.BondComponent (data.layers.atomsAt layer) →
        Finset (data.incidence.Atom × data.incidence.Atom),
        family.card = ∑ c ∈ selected, (fiber c).card ∧
        (∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ family ∧
          ∀ pr ∈ fiber c,
            pr.1 ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) c ∧
            pr.2 ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) c) ∧
        (∀ pr ∈ family, ∃ c ∈ selected, pr ∈ fiber c) ∧
        (∀ c c', c ≠ c' → Disjoint (fiber c) (fiber c')) := by
  let owner : (data.incidence.Atom × data.incidence.Atom) →
      Option (data.incidence.BondComponent (data.layers.atomsAt layer)) := fun pr =>
    if h : pr ∈ family then some (data.incidence.atomBondComponent (data.layers.atomsAt layer)
      ⟨pr.1, (data.layers.mem_atomsAt layer pr.1).mpr (onLayer pr h)⟩) else none
  let fiber := fun c => family.filter (fun pr => owner pr = some c)
  let selected := Finset.univ.filter (fun c => (fiber c).Nonempty)
  have noNone : family.filter (fun pr => owner pr = none) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro pr member
    obtain ⟨inFamily, none⟩ := Finset.mem_filter.mp member
    simp only [owner, dite_eq_left inFamily] at none
    cases none
  have total : family.card = ∑ c, (fiber c).card := by
    have sum : family.card = ∑ tag, (family.filter (fun pr => owner pr = tag)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    simpa only [Fintype.sum_option, noNone, Finset.card_empty, Nat.zero_add] using sum
  have selectedSum : (∑ c ∈ selected, (fiber c).card) = ∑ c, (fiber c).card := by
    apply Finset.sum_subset (Finset.subset_univ selected)
    intro c _ absent
    have empty : fiber c = ∅ := by
      by_contra different
      apply absent
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr different⟩
    rw [empty, Finset.card_empty]
  refine ⟨selected, fiber, total.trans selectedSum.symm, ?_, ?_, ?_⟩
  · intro c member
    refine ⟨(Finset.mem_filter.mp member).2, Finset.filter_subset _ _, ?_⟩
    intro pr pairMember
    obtain ⟨inFamily, named⟩ := Finset.mem_filter.mp pairMember
    have carrier := q1217_original_layer_primitive_pair_component data wf layer pr.1 pr.2
      (onLayer pr inFamily) (primitive pr inFamily)
    have equal : data.incidence.atomBondComponent (data.layers.atomsAt layer)
        ⟨pr.1, (data.layers.mem_atomsAt layer pr.1).mpr (onLayer pr inFamily)⟩ = c := by
      exact Option.some.inj (by simpa only [owner, dite_eq_left inFamily] using named)
    simpa only [equal] using carrier
  · intro pr member
    let c := data.incidence.atomBondComponent (data.layers.atomsAt layer)
      ⟨pr.1, (data.layers.mem_atomsAt layer pr.1).mpr (onLayer pr member)⟩
    have pairMember : pr ∈ fiber c := Finset.mem_filter.mpr
      ⟨member, by simp only [owner, dite_eq_left member, c]⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨pr, pairMember⟩⟩, pairMember⟩
  · intro c c' different
    apply Finset.disjoint_left.mpr
    intro pr first last
    exact different (Option.some.inj ((Finset.mem_filter.mp first).2.symm.trans
      (Finset.mem_filter.mp last).2))

end Boltzmann.HardSphere
