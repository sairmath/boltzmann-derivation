module

public import Boltzmann.Estimates.Prop1213ActualLineExceptions
public import Boltzmann.Estimates.Prop1213ClosedSubsetOwners

/-!
# Count atomless line and nonempty subset defects together

Both exceptional lines and rootless components of a bond-closed physical
subset inject into the literal complete rootless inventory. Their images
are disjoint: the first has no physical atom, while every component of
the subset has an actual representative atom. Thus they share one budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Actual atomless ascent exceptions and rootless components of a
bond-closed physical subset together cost at most the complete root defect. -/
theorem q1213_actual_line_and_subset_defects_le_unrooted
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (gamma : ℕ)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (layer : AtomLayer data.layers.bounds) (S : Finset data.incidence.Atom)
    (subset : S ⊆ data.layers.atomsAt layer)
    (closed : data.incidence.tr129BondClosedIn (data.layers.atomsAt layer) S) :
    (data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
        Nat.card {component : data.incidence.BondComponent S //
          ¬ ∃ line : data.incidence.Line, data.layers.LineCrossesAt line layer ∧
            data.incidence.tr129ComponentMeetsLine S component line} ≤
      (q1213UnrootedPhysicalComponents data layer).card := by
  classical
  let L := {line // line ∈ data.incidence.tr129ClauseSevenExceptions R gamma layer}
  let C := {component : data.incidence.BondComponent S //
    ¬ ∃ line : data.incidence.Line, data.layers.LineCrossesAt line layer ∧
      data.incidence.tr129ComponentMeetsLine S component line}
  let occurring : L → data.ExactLayerLine layer := fun line => ⟨line.val,
    (data.layers.mem_linesOccurringAt layer line.val).mpr
      ((data.incidence.tr129mem_clauseSevenExceptions R gamma layer line.val).mp line.property).1⟩
  let lineOwner := fun line => data.exactLayerComponentOfLine layer (occurring line)
  let componentOwner := fun component : C => q1213PhysicalSubsetOwner data wf layer S subset component.val
  have lineInside : ∀ line, lineOwner line ∈ q1213UnrootedPhysicalComponents data layer := by
    intro line
    have bad := q1213_actual_line_exception_atomless data R gamma empty cap layer line.val line.property
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro rooted
    obtain ⟨root, crossing, same⟩ := (Finset.mem_filter.mp rooted).2
    have equal := q1213_atomless_physical_owner_eq data layer (occurring line) root bad.1 same.symm
    exact bad.2 (by simpa only [← equal] using crossing)
  have componentInside : ∀ component, componentOwner component ∈ q1213UnrootedPhysicalComponents data layer := by
    intro component
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun rooted => component.property
      ((q1213_physical_subset_owner_rooted_iff data wf layer S subset closed component.val).mp rooted)⟩
  have lineInjective : Function.Injective lineOwner := by
    intro first second same
    have bad := q1213_actual_line_exception_atomless data R gamma empty cap layer first.val first.property
    have equal := q1213_atomless_physical_owner_eq data layer (occurring first) (occurring second) bad.1 same
    apply Subtype.ext
    exact congrArg (fun line : data.ExactLayerLine layer => line.val) equal
  have componentInjective : Function.Injective componentOwner := by
    intro first second same
    exact Subtype.ext (q1213_physical_subset_owner_injective data wf layer S subset closed same)
  have separate : ∀ line component, lineOwner line ≠ componentOwner component := by
    intro line component same
    have bad := q1213_actual_line_exception_atomless data R gamma empty cap layer line.val line.property
    obtain ⟨atomLine, meets, owner⟩ := q1213_physical_subset_owner_has_atom data wf layer S subset component.val
    have equal := q1213_atomless_physical_owner_eq data layer (occurring line) atomLine bad.1 (same.trans owner)
    exact bad.1 (by simpa only [← equal] using meets)
  let both : L ⊕ C → {component // component ∈ q1213UnrootedPhysicalComponents data layer} :=
    Sum.elim (fun line => ⟨lineOwner line, lineInside line⟩)
      (fun component => ⟨componentOwner component, componentInside component⟩)
  have injective : Function.Injective both := by
    intro first second equal
    have owners := congrArg Subtype.val equal
    cases first with
    | inl line =>
        cases second with
        | inl other => exact congrArg Sum.inl (lineInjective owners)
        | inr component => exact False.elim (separate line component owners)
    | inr component =>
        cases second with
        | inl line => exact False.elim (separate line component owners.symm)
        | inr other => exact congrArg Sum.inr (componentInjective owners)
  have count := Nat.card_le_card_of_injective both injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, L, C, Fintype.card_coe] using count

end Boltzmann.HardSphere
