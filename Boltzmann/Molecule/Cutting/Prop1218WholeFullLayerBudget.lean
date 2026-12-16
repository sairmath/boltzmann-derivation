module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourCompleteSource
public import Boltzmann.Molecule.Cutting.ForestUnion

/-!
# Charge original whole full components to the original layer budgets

Choose an atom of each full whole component and the induced layer component
containing that atom. Fullness restricts to this actual layer component.
Mapping back to the whole component proves the choice is injective into
the disjoint sum of full upper and full lower components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

/-- The original whole full-component cost is bounded by the two original
layer full-component budgets, even when a whole component meets both layers. -/
theorem p1218_whole_full_components_le_layers
    (M : RawIncidence) (U : M.proposition1217UD) (whole : U.state = Finset.univ) :
    (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      ∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4)).card ≤
      M.proposition1217FullComponentNumber U +
        Nat.card {c : M.BondComponent U.lower //
          ∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4} := by
  let source := {c : M.BondComponent Finset.univ //
    ∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4}
  let upper := {c : M.BondComponent U.upper //
    ∀ a ∈ M.componentOfClass U.upper c, M.degreeIn U.state a = 4}
  let lower := {c : M.BondComponent U.lower //
    ∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4}
  let target := upper ⊕ lower
  let back : target → M.BondComponent Finset.univ := Sum.elim
    (fun c => M.forestUnionInclComponent (Finset.subset_univ U.upper) c.val)
    (fun c => M.forestUnionInclComponent (Finset.subset_univ U.lower) c.val)
  have hit (c : source) : ∃ x : target, back x = c.val := by
    obtain ⟨a, rep⟩ := Quotient.exists_rep c.val
    have containing (L : Finset M.Atom) (member : a.val ∈ L) :
        ∃ q : {q : M.BondComponent L //
            ∀ b ∈ M.componentOfClass L q, M.degreeIn U.state b = 4},
          M.forestUnionInclComponent (Finset.subset_univ L) q.val = c.val := by
      let q := M.atomBondComponent L ⟨a.val, member⟩
      have mapped : M.forestUnionInclComponent (Finset.subset_univ L) q = c.val := by
        rw [M.forestUnion_inclComponent_atom]
        exact rep
      have full : ∀ b ∈ M.componentOfClass L q, M.degreeIn U.state b = 4 := by
        intro b inQ
        obtain ⟨inL, component⟩ := (M.mem_componentOfClass L q b).mp inQ
        have original := congrArg (M.forestUnionInclComponent (Finset.subset_univ L)) component
        rw [M.forestUnion_inclComponent_atom, mapped] at original
        have inWhole : b ∈ M.toyBondComponentAtoms Finset.univ c.val :=
          (M.toy_mem_bondComponentAtoms Finset.univ c.val ⟨b, Finset.mem_univ _⟩).mpr original
        rw [whole]
        exact c.property b inWhole
      exact ⟨⟨q, full⟩, mapped⟩
    have inUnion : a.val ∈ U.upper ∪ U.lower := by
      rw [U.union_eq, whole]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp inUnion with inUpper | inLower
    · obtain ⟨q, mapped⟩ := containing U.upper inUpper
      exact ⟨Sum.inl q, mapped⟩
    · obtain ⟨q, mapped⟩ := containing U.lower inLower
      exact ⟨Sum.inr q, mapped⟩
  let choose : source → target := fun c => Classical.choose (hit c)
  have returns (c : source) : back (choose c) = c.val := Classical.choose_spec (hit c)
  have injective : Function.Injective choose := by
    intro c e same
    apply Subtype.ext
    exact (returns c).symm.trans ((congrArg back same).trans (returns e))
  have bound : Nat.card source ≤ Nat.card upper + Nat.card lower := by
    have count := Nat.card_le_card_of_injective choose injective
    change Nat.card source ≤ Nat.card (upper ⊕ lower) at count
    rwa [Nat.card_sum] at count
  change _ ≤ Nat.card upper + Nat.card lower
  simpa only [source, Nat.card_eq_fintype_card, Fintype.card_subtype] using bound

end Boltzmann.Molecule.RawIncidence
