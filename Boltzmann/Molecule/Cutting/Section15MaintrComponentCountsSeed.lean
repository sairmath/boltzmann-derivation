module

public import Boltzmann.Molecule.Cutting.Section15Select2Connected
public import Boltzmann.Molecule.Cutting.Section15Select2ProperDegrees

/-!
# Section 15: every actual SELECT2 component retains an original seed

Locked source: arXiv:2408.07818v3, Definition 15.7 and Proposition 15.10,
pages 182--185. Every current family member contains an original seed,
because neither merging nor a fresh excursion deletes one. Connectivity
then connects every selected atom to a seed through the selected carrier.
This is the source of the full-component budget: a component consisting
entirely of degree-four atoms cannot be represented only by degree-three
seeds. No assumed component count or chosen final witness is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Literal seed incidence is preserved by each genuine path operation. -/
theorem Section15Select2Step.section15Maintr_seed_hit
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A seed : Finset M.Atom} {family next : M.Section15Select2Family}
    (step : M.Section15Select2Step orientation A family next)
    (hit : ∀ U ∈ family, (U ∩ seed).Nonempty) :
    ∀ U ∈ next, (U ∩ seed).Nonempty := by
  cases step with
  | merge step =>
    cases step with
    | merge path first second different shortest short clean =>
      intro W member
      rcases Finset.mem_insert.mp member with rfl | member
      · obtain ⟨a, both⟩ := hit _ first
        obtain ⟨inU, seeded⟩ := Finset.mem_inter.mp both
        exact ⟨a, Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ inU), seeded⟩⟩
      · exact hit W (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase member))
  | excursion path first start last short fresh clean noMerge =>
    intro W member
    rcases Finset.mem_insert.mp member with rfl | member
    · obtain ⟨a, both⟩ := hit _ first
      obtain ⟨inU, seeded⟩ := Finset.mem_inter.mp both
      exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ inU, seeded⟩⟩
    · exact hit W (Finset.mem_of_mem_erase member)

/-- No component of the constructed family arises without a seed. -/
theorem Section15Select2Run.section15Maintr_seed_hit
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A seed : Finset M.Atom} {family final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A family steps final)
    (hit : ∀ U ∈ family, (U ∩ seed).Nonempty) :
    ∀ U ∈ final, (U ∩ seed).Nonempty := by
  induction run with
  | nil => exact hit
  | cons step _ ih => exact ih (step.section15Maintr_seed_hit hit)

/-- Each actually selected atom is connected inside that same selected
set to an atom in the ORIGINAL seed `Z ∪ Y`. -/
theorem section15Maintr_SELECT2_seed_connected (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Z Y : Finset M.Atom)
    (hZ : Z ⊆ A) (hY : Y ⊆ A)
    (a : M.AtomIn (M.section15SELECT2 orientation A Z Y hZ hY)) :
    ∃ b : M.AtomIn (M.section15SELECT2 orientation A Z Y hZ hY),
      b.1 ∈ Z ∪ Y ∧ M.SameBondComponentWithin
        (M.section15SELECT2 orientation A Z Y hZ hY) a b := by
  let execution := M.section15Select2Execution orientation A Y Z hY hZ
  have spec := M.section15Select2Execution_spec orientation A Y Z hY hZ
  have initial : ∀ U ∈ M.section15Select2Initial (Z ∪ Y), (U ∩ (Z ∪ Y)).Nonempty := by
    intro U member
    obtain ⟨n, inU⟩ := M.section15Select2Initial_nonempty_member (Z ∪ Y) member
    have inSeed : n ∈ Z ∪ Y := by
      have support := M.section15Select2_member_subset_support member inU
      rwa [M.section15Select2Initial_support] at support
    exact ⟨n, Finset.mem_inter.mpr ⟨inU, inSeed⟩⟩
  have hit := spec.1.section15Maintr_seed_hit initial
  obtain ⟨U, member, inU⟩ := (M.mem_section15Select2Support execution.2 a.1).mp a.2
  obtain ⟨b, both⟩ := hit U member
  have bInU := (Finset.mem_inter.mp both).1
  let lift : M.AtomIn U → M.AtomIn (M.section15SELECT2 orientation A Z Y hZ hY) :=
    fun n => ⟨n.1, M.section15Select2_member_subset_support member n.2⟩
  refine ⟨lift ⟨b, bInU⟩, (Finset.mem_inter.mp both).2, ?_⟩
  have same := (spec.2.2.2.2.2.1 U member).2 ⟨a.1, inU⟩ ⟨b, bInU⟩
  change M.SameBondComponentWithin _ (lift ⟨a.1, inU⟩) (lift ⟨b, bInU⟩)
  have transport : ∀ x y : M.AtomIn U, M.SameBondComponentWithin U x y →
      M.SameBondComponentWithin _ (lift x) (lift y) := by
    intro x y connected
    induction connected with
    | rel x y adjacent => exact Relation.EqvGen.rel _ _ adjacent
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact transport _ _ same

/-- Full selected components have an original marked atom: their seed
cannot be a degree-three atom in the original current state. -/
theorem section15Maintr_SELECT2_full_component_marked (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Y : Finset M.Atom) (hY : Y ⊆ A)
    (c : M.BondComponent (M.section15SELECT2 orientation A
      (M.section15DegreeThreeAtoms A) Y (Finset.filter_subset _ _) hY))
    (full : ∀ a : M.AtomIn (M.section15SELECT2 orientation A
        (M.section15DegreeThreeAtoms A) Y (Finset.filter_subset _ _) hY),
      M.atomBondComponent _ a = c → M.degreeIn A a.1 = 4) :
    ∃ b : M.AtomIn (M.section15SELECT2 orientation A
      (M.section15DegreeThreeAtoms A) Y (Finset.filter_subset _ _) hY),
      b.1 ∈ Y ∧ M.atomBondComponent _ b = c := by
  let a := Quotient.out c
  obtain ⟨b, seed, same⟩ := M.section15Maintr_SELECT2_seed_connected orientation A
    (M.section15DegreeThreeAtoms A) Y (Finset.filter_subset _ _) hY a
  have component : M.atomBondComponent _ b = c :=
    ((M.bondComponentMk_eq_iff _ a b).mpr same).symm.trans (Quotient.out_eq c)
  refine ⟨b, ?_, component⟩
  rcases Finset.mem_union.mp seed with degreeThree | marked
  · have three := (Finset.mem_filter.mp degreeThree).2
    have four := full b component
    omega
  · exact marked

/-- The actual full selected-component budget is the original marked
atom count, not the larger `Y ∪ Z` seed count. The injection chooses an
actual marked atom in each distinct original component. -/
theorem section15Maintr_SELECT2_full_component_count_le (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Y : Finset M.Atom) (hY : Y ⊆ A) :
    (Finset.univ.filter (fun c : M.BondComponent (M.section15SELECT2 orientation A
      (M.section15DegreeThreeAtoms A) Y (Finset.filter_subset _ _) hY) =>
        ∀ a : M.AtomIn (M.section15SELECT2 orientation A
          (M.section15DegreeThreeAtoms A) Y (Finset.filter_subset _ _) hY),
          M.atomBondComponent _ a = c → M.degreeIn A a.1 = 4)).card ≤ Y.card := by
  let selected := M.section15SELECT2 orientation A (M.section15DegreeThreeAtoms A) Y
    (Finset.filter_subset _ _) hY
  let fullComponents := Finset.univ.filter (fun c : M.BondComponent selected =>
    ∀ a : M.AtomIn selected, M.atomBondComponent selected a = c → M.degreeIn A a.1 = 4)
  have witness (c : ↥fullComponents) : ∃ b : M.AtomIn selected,
      b.1 ∈ Y ∧ M.atomBondComponent selected b = c.1 :=
    M.section15Maintr_SELECT2_full_component_marked orientation A Y hY c.1
      (Finset.mem_filter.mp c.2).2
  let mark (c : ↥fullComponents) := Classical.choose (witness c)
  have marked (c : ↥fullComponents) := Classical.choose_spec (witness c)
  let map : ↥fullComponents → M.AtomIn Y := fun c => ⟨(mark c).1, (marked c).1⟩
  have injective : Function.Injective map := by
    intro c e same
    have original : (mark c).val = (mark e).val := congrArg (fun n : M.AtomIn Y => n.val) same
    have atom : mark c = mark e := Subtype.ext original
    apply Subtype.ext
    exact (marked c).2.symm.trans ((congrArg (M.atomBondComponent selected) atom).trans (marked e).2)
  have bound := Fintype.card_le_of_injective map injective
  simpa only [Fintype.card_coe] using bound

end
end Boltzmann.Molecule.RawIncidence
