module

public import Boltzmann.Molecule.Cutting.Prop132OriginalGoodGain

/-!
# Original lower-component split in Proposition 13.3

The component family is defined by the presence of actual original
one- or two-connection atoms. Choosing one such atom per component is
injective because original bond components are disjoint. The two-way
half split follows from the exact component partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Original lower components containing an original M1 or M2 atom. -/
noncomputable def proposition133ConnectionComponents (M : RawIncidence)
    (U : M.proposition1217UD) : Finset (M.BondComponent U.lower) := by
  classical
  exact Finset.univ.filter (fun c =>
    (M.componentOfClass U.lower c ∩ M.proposition132Connections U).Nonempty)

/-- Every selected original lower component supplies a different original
connection atom. This is a consequence of component disjointness. -/
theorem p133_connection_components_card_le (U : M.proposition1217UD) :
    (M.proposition133ConnectionComponents U).card ≤ (M.proposition132Connections U).card := by
  classical
  let components := M.proposition133ConnectionComponents U
  have witness (c : {c // c ∈ components}) :
      ∃ a : M.Atom, a ∈ M.proposition132Connections U ∧ a ∈ M.componentOfClass U.lower c.1 := by
    obtain ⟨a, member⟩ := (Finset.mem_filter.mp c.2).2
    obtain ⟨inside, connection⟩ := Finset.mem_inter.mp member
    exact ⟨a, connection, inside⟩
  let assign : {c // c ∈ components} → {a // a ∈ M.proposition132Connections U} :=
    fun c => ⟨Classical.choose (witness c), (Classical.choose_spec (witness c)).1⟩
  have injective : Function.Injective assign := by
    intro c e equal
    have atoms : (assign c).1 = (assign e).1 := congrArg Subtype.val equal
    have inC := (Classical.choose_spec (witness c)).2
    have inE := (Classical.choose_spec (witness e)).2
    change (assign c).1 ∈ M.componentOfClass U.lower c.1 at inC
    change (assign e).1 ∈ M.componentOfClass U.lower e.1 at inE
    have both : (assign c).1 ∈ M.componentOfClass U.lower e.1 := atoms ▸ inE
    obtain ⟨_, hc⟩ := (M.mem_componentOfClass U.lower c.1 _).mp inC
    obtain ⟨_, he⟩ := (M.mem_componentOfClass U.lower e.1 _).mp both
    exact Subtype.ext (hc.symm.trans he)
  have count := Fintype.card_le_of_injective assign injective
  simpa only [Fintype.card_coe] using count

/-- Either at least half of the original lower components contain a
connection atom, or at least half contain none. -/
theorem p133_lower_components_half_split (U : M.proposition1217UD) :
    M.bondComponentNumber U.lower ≤ 2 * (M.proposition133ConnectionComponents U).card ∨
      M.bondComponentNumber U.lower ≤
        2 * ((Finset.univ : Finset (M.BondComponent U.lower)) \ M.proposition133ConnectionComponents U).card := by
  classical
  have partition := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (M.proposition133ConnectionComponents U))
  rw [Finset.card_univ, M.def128_card_bondComponent] at partition
  omega

end Boltzmann.Molecule.RawIncidence
