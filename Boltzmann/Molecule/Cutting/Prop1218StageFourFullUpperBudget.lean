module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourPhysicalIteration

/-!
# Initial full-upper budget for the same actual Stage 4 execution

Native full upper components retain distinct original full upper identities.
A UD-boundary operation removes one such identity; an isolated operation
creates none, even when its removed atoms are not full. The resulting
potential uses exactly the full-component number in the original Reduction 2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem retained_full_atom
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    ∀ (components : free.incidence.BondComponent W.upper ↪ data.incidence.BondComponent U.upper),
      (∀ q : free.incidence.AtomIn W.upper,
        components (free.incidence.atomBondComponent W.upper q) =
          data.incidence.atomBondComponent U.upper
            ⟨(atoms q.val).val, (Finset.mem_filter.mp q.property).2⟩) →
      ∀ c : free.incidence.BondComponent W.upper,
        (∀ b ∈ free.incidence.componentOfClass W.upper c, free.incidence.degreeIn W.state b = 4) →
        ∀ a ∈ data.incidence.componentOfClass U.upper (components c), a ∉ A →
          data.incidence.degreeIn U.state a = 4 := by
  intro free W atoms components commutes c full a member outside
  obtain ⟨aUpper, original⟩ := (data.incidence.mem_componentOfClass U.upper (components c) a).mp member
  let b := atoms.symm ⟨a, decide_eq_true (Finset.mem_compl.mpr outside)⟩
  have decoded : (atoms b).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
  have bUpper : b ∈ W.upper := Finset.mem_filter.mpr ⟨Finset.mem_univ _, decoded.symm ▸ aUpper⟩
  have nativeComp : free.incidence.atomBondComponent W.upper ⟨b, bUpper⟩ = c := by
    apply components.injective
    rw [commutes]
    simpa only [decoded] using original
  have nativeMember : b ∈ free.incidence.componentOfClass W.upper c :=
    (free.incidence.mem_componentOfClass W.upper c b).mpr ⟨bUpper, nativeComp⟩
  have degree := p1218_actual_free_output_degree_sdiff data wf Aᶜ ∅ (Finset.empty_subset _) b
  have exactDegree : free.incidence.degreeIn Finset.univ b =
      data.incidence.degreeIn Finset.univ (atoms b).val := by
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using degree
  rw [whole, ← decoded]
  exact exactDegree.symm.trans (full b nativeMember)

/-- The full-upper count cannot increase under a fixed full-subset cut.
This restriction of the literal component injection needs no location
assumption on the removed subset and therefore also applies with layers exchanged. -/
theorem p1218_stageFour_free_full_upper_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom)
    (fullA : data.incidence.r106IsFullIn Finset.univ A) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.proposition1217FullComponentNumber W ≤
      data.incidence.proposition1217FullComponentNumber U := by
  classical
  intro free W
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  let components : free.incidence.BondComponent W.upper ↪ data.incidence.BondComponent U.upper :=
    p1218_stageFour_free_layer_component_original data wf hbond U.upper A boundary
  have commutes (q : free.incidence.AtomIn W.upper) :
      components (free.incidence.atomBondComponent W.upper q) =
        data.incidence.atomBondComponent U.upper
          ⟨(atoms q.val).val, (Finset.mem_filter.mp q.property).2⟩ := rfl
  let source := {c : free.incidence.BondComponent W.upper //
    ∀ b ∈ free.incidence.componentOfClass W.upper c, free.incidence.degreeIn W.state b = 4}
  let target := {c : data.incidence.BondComponent U.upper //
    ∀ a ∈ data.incidence.componentOfClass U.upper c, data.incidence.degreeIn U.state a = 4}
  have originalFull (c : source) :
      ∀ a ∈ data.incidence.componentOfClass U.upper (components c.val),
        data.incidence.degreeIn U.state a = 4 := by
    intro a member
    by_cases removed : a ∈ A
    · rw [whole]
      exact fullA a removed
    · exact retained_full_atom data wf U whole A components commutes c.val c.property a member removed
  let map : source ↪ target := ⟨fun c => ⟨components c.val, originalFull c⟩,
    fun c d equal => Subtype.ext (components.injective (congrArg Subtype.val equal))⟩
  change Nat.card source ≤ Nat.card target
  exact Nat.card_le_card_of_injective map map.injective

/-- Every fixed UD-boundary operation consumes one original full upper
component, with surviving native full components charged disjointly. -/
theorem p1218_stageFour_free_full_upper_potential
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
    (fullA : data.incidence.r106IsFullIn Finset.univ A) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.proposition1217FullComponentNumber W +
        (if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0) ≤
      data.incidence.proposition1217FullComponentNumber U := by
  classical
  intro free W
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  let components : free.incidence.BondComponent W.upper ↪ data.incidence.BondComponent U.upper :=
    p1218_stageFour_free_layer_component_original data wf hbond U.upper A boundary
  have commutes (q : free.incidence.AtomIn W.upper) :
      components (free.incidence.atomBondComponent W.upper q) =
        data.incidence.atomBondComponent U.upper
          ⟨(atoms q.val).val, (Finset.mem_filter.mp q.property).2⟩ := rfl
  let source := {c : free.incidence.BondComponent W.upper //
    ∀ b ∈ free.incidence.componentOfClass W.upper c, free.incidence.degreeIn W.state b = 4}
  let target := {c : data.incidence.BondComponent U.upper //
    ∀ a ∈ data.incidence.componentOfClass U.upper c, data.incidence.degreeIn U.state a = 4}
  have originalFull (c : source) :
      ∀ a ∈ data.incidence.componentOfClass U.upper (components c.val),
        data.incidence.degreeIn U.state a = 4 := by
    intro a member
    by_cases removed : a ∈ A
    · rw [whole]
      exact fullA a removed
    · exact retained_full_atom data wf U whole A components commutes c.val c.property a member removed
  let map : source ↪ target := ⟨fun c => ⟨components c.val, originalFull c⟩,
    fun c d equal => Subtype.ext (components.injective (congrArg Subtype.val equal))⟩
  change Nat.card source + (if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0) ≤ Nat.card target
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  by_cases connection : data.incidence.proposition1217IsUDConnection U e.val
  · rw [ite_eq_left connection]
    obtain ⟨removed, contained⟩ := p1218_stageFour_ud_boundary_removes_upper_component
      data.incidence hbond U A inside boundary connection
    have removedFull : ∀ a ∈ data.incidence.componentOfClass U.upper removed,
        data.incidence.degreeIn U.state a = 4 := by
      intro a member
      obtain ⟨aUpper, equal⟩ := (data.incidence.mem_componentOfClass U.upper removed a).mp member
      rw [whole]
      exact fullA a (contained ((data.incidence.toy_mem_bondComponentAtoms U.upper removed ⟨a, aUpper⟩).mpr equal))
    have absent : (⟨removed, removedFull⟩ : target) ∉ Set.range map := by
      rintro ⟨c, equal⟩
      have compEq : components c.val = removed := congrArg Subtype.val equal
      let r : free.incidence.AtomIn W.upper := Quotient.out c.val
      have originalEq : data.incidence.atomBondComponent U.upper
          ⟨(atoms r.val).val, (Finset.mem_filter.mp r.property).2⟩ = removed :=
        (commutes r).symm.trans ((congrArg components (Quotient.out_eq c.val)).trans compEq)
      have member := (data.incidence.toy_mem_bondComponentAtoms U.upper removed
        ⟨(atoms r.val).val, (Finset.mem_filter.mp r.property).2⟩).mpr originalEq
      exact (Finset.mem_compl.mp (of_decide_eq_true (atoms r.val).property)) (contained member)
    exact Fintype.card_lt_of_injective_of_notMem map map.injective absent
  · rw [ite_eq_right connection, Nat.add_zero]
    exact Fintype.card_le_of_embedding map

/-- Isolated removal creates no full upper component: every atom of each
surviving original upper component is retained, regardless of removed degrees. -/
theorem p1218_stageFour_isolated_full_upper_potential
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.proposition1217FullComponentNumber W ≤
      data.incidence.proposition1217FullComponentNumber U := by
  classical
  intro free W
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  let components : free.incidence.BondComponent W.upper ↪ data.incidence.BondComponent U.upper :=
    p1218_stageFour_isolated_layer_component_original data wf hbond U.upper A boundary
  have commutes (q : free.incidence.AtomIn W.upper) :
      components (free.incidence.atomBondComponent W.upper q) =
        data.incidence.atomBondComponent U.upper
          ⟨(atoms q.val).val, (Finset.mem_filter.mp q.property).2⟩ := rfl
  let source := {c : free.incidence.BondComponent W.upper //
    ∀ b ∈ free.incidence.componentOfClass W.upper c, free.incidence.degreeIn W.state b = 4}
  let target := {c : data.incidence.BondComponent U.upper //
    ∀ a ∈ data.incidence.componentOfClass U.upper c, data.incidence.degreeIn U.state a = 4}
  have originalFull (c : source) :
      ∀ a ∈ data.incidence.componentOfClass U.upper (components c.val),
        data.incidence.degreeIn U.state a = 4 := by
    intro a member
    have outside : a ∉ A := by
      obtain ⟨aUpper, original⟩ := (data.incidence.mem_componentOfClass U.upper (components c.val) a).mp member
      let r : free.incidence.AtomIn W.upper := Quotient.out c.val
      have decoded : data.incidence.atomBondComponent U.upper
          ⟨(atoms r.val).val, (Finset.mem_filter.mp r.property).2⟩ = components c.val :=
        (commutes r).symm.trans (congrArg components (Quotient.out_eq c.val))
      have path := (data.incidence.bondComponentMk_eq_iff U.upper _ _).mp (original.trans decoded.symm)
      have same := p1218_stageFour_isolated_component_membership data.incidence hbond U.upper A boundary _ _ path
      exact fun removed => (Finset.mem_compl.mp (of_decide_eq_true (atoms r.val).property)) (same.mp removed)
    exact retained_full_atom data wf U whole A components commutes c.val c.property a member outside
  let map : source ↪ target := ⟨fun c => ⟨components c.val, originalFull c⟩,
    fun c d equal => Subtype.ext (components.injective (congrArg Subtype.val equal))⟩
  change Nat.card source ≤ Nat.card target
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_embedding map

/-- The same mixed actual execution charges its UD-boundary counter and
terminal full upper components to the original full upper component number. -/
theorem p1218_stageFour_actual_trace_full_upper_budget
    {data last : MoleculeData} {U : data.incidence.proposition1217UD}
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualTrace data U tallies last V n) :
    n + last.incidence.proposition1217FullComponentNumber V ≤
      data.incidence.proposition1217FullComponentNumber U := by
  induction trace with
  | nil data U => exact Nat.zero_add _ ▸ le_refl _
  | fixed data wf hbond U whole A inside full e boundary tally start rest ih =>
      have potential := p1218_stageFour_free_full_upper_potential data wf hbond U whole A inside full boundary
      omega
  | isolated data wf hbond U whole A inside nonempty boundary tally start rest ih =>
      have potential := p1218_stageFour_isolated_full_upper_potential data wf hbond U whole A boundary
      omega

end Boltzmann.Molecule.RawIncidence
