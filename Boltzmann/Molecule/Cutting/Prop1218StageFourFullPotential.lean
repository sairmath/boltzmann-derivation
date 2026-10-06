module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeComponentMap

/-!
# Full-component potential across an actual Stage 4 fixed cut

Each full native free component maps injectively to an original full
component not wholly removed. Original atoms missing from that native
component are in the removed subset, where fullness is a source hypothesis.
The source components wholly removed and those still represented are
disjoint budgets, so their counts can pay for the fixed tally and the
next actual remainder together.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- A full native free component has its literal original full component,
and that original component is not wholly contained in the removed set. -/
theorem p1218_stageFour_free_full_component_original
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) (fullA : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let components := p1218_stageFour_free_component_original data wf hbond A boundary
    ∀ c : free.incidence.BondComponent Finset.univ,
      (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4) →
      (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ (components c),
        data.incidence.degreeIn Finset.univ a = 4) ∧
      ¬ data.incidence.toyBondComponentAtoms Finset.univ (components c) ⊆ A := by
  classical
  intro free components c full
  let M := data.incidence
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  have component (a : free.incidence.Atom) :
      components (free.incidence.atomBondComponent Finset.univ ⟨a, Finset.mem_univ _⟩) =
        M.atomBondComponent Finset.univ ⟨(atoms a).val, Finset.mem_univ _⟩ := rfl
  constructor
  · intro a member
    by_cases removed : a ∈ A
    · exact fullA a removed
    · let b := atoms.symm ⟨a, decide_eq_true (Finset.mem_compl.mpr removed)⟩
      have decoded : (atoms b).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
      have nativeComp : free.incidence.atomBondComponent Finset.univ ⟨b, Finset.mem_univ _⟩ = c := by
        apply components.injective
        rw [component]
        have original : M.atomBondComponent Finset.univ ⟨a, Finset.mem_univ _⟩ = components c :=
          (M.toy_mem_bondComponentAtoms Finset.univ (components c) ⟨a, Finset.mem_univ _⟩).mp member
        simpa only [decoded] using original
      have nativeMember : b ∈ free.incidence.toyBondComponentAtoms Finset.univ c :=
        (free.incidence.toy_mem_bondComponentAtoms Finset.univ c ⟨b, Finset.mem_univ _⟩).mpr nativeComp
      have degree := p1218_actual_free_output_degree_sdiff data wf Aᶜ ∅ (Finset.empty_subset _) b
      have exactDegree : free.incidence.degreeIn Finset.univ b = M.degreeIn Finset.univ (atoms b).val := by
        simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using degree
      rw [← decoded]
      exact exactDegree.symm.trans (full b nativeMember)
  · intro contained
    let representative : free.incidence.AtomIn Finset.univ := Quotient.out c
    have representativeEq : free.incidence.atomBondComponent Finset.univ representative = c := Quotient.out_eq c
    have originalMember : (atoms representative.val).val ∈ M.toyBondComponentAtoms Finset.univ (components c) := by
      apply (M.toy_mem_bondComponentAtoms Finset.univ (components c) ⟨(atoms representative.val).val, Finset.mem_univ _⟩).mpr
      exact (component representative.val).symm.trans (congrArg components representativeEq)
    exact (Finset.mem_compl.mp (of_decide_eq_true (atoms representative.val).property)) (contained originalMember)

/-- The actual remaining full components inject into the original full
components not wholly removed, using their original component identities. -/
theorem p1218_stageFour_free_full_components_card_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) (fullA : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4)).card ≤
    (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4) ∧
      ¬ data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card := by
  classical
  intro free
  let components := p1218_stageFour_free_component_original data wf hbond A boundary
  apply Finset.card_le_card_of_injOn components
  · intro c member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      p1218_stageFour_free_full_component_original data wf hbond A fullA boundary c (Finset.mem_filter.mp member).2⟩
  · intro c _ d _ equal
    exact components.injective equal

/-- Source full components wholly removed and full components of the
actual free remainder share a single disjoint original-component budget.
This is the one-step potential inequality needed for cumulative Four
charging; it does not repeatedly charge the whole original count. -/
theorem p1218_stageFour_full_component_potential
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) (fullA : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4) ∧
      data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card +
    (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4)).card ≤
    (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
      ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card := by
  classical
  intro free
  let full := Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
    ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)
  have partition := Finset.card_filter_add_card_filter_not (s := full)
    (fun c => data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)
  simp only [full, Finset.filter_filter] at partition
  have retained := p1218_stageFour_free_full_components_card_le data wf hbond A fullA boundary
  exact (Nat.add_le_add_left retained _).trans partition.le

end Boltzmann.Molecule.RawIncidence
