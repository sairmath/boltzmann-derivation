module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFullLowerBudget

/-!
# Upper subset exclusions after detached cleanup

An isolated removal retains every bond meeting a retained atom. Its exact
native bond injection identifies the boundary of each native subset with
the boundary of that subset's literal original atom image. This transports
both Stage 4 stopping conditions through the final detached lower cleanup.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Isolated removal preserves the exact boundary cardinality of every
retained atom subset under the literal native atom decoder. -/
theorem p1218_isolated_actual_boundary_card
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    ∀ B : Finset free.incidence.Atom,
      (free.incidence.udIntactBondsBetween native Finset.univ B (Finset.univ \ B)).card =
        (data.incidence.udIntactBondsBetween hbond Finset.univ
          (B.image (fun a => (atoms a).val)) (Finset.univ \ B.image (fun a => (atoms a).val))).card := by
  intro free atoms native B
  let M := data.incidence
  let C := B.image (fun a => (atoms a).val)
  let old := M.udIntactBondsBetween hbond Finset.univ C (Finset.univ \ C)
  let fresh := free.incidence.udIntactBondsBetween native Finset.univ B (Finset.univ \ B)
  obtain ⟨bonds, parents, children, _literal, range⟩ := p1218_stageFour_isolated_bond_range data wf hbond A boundary
  have injective : Function.Injective (fun a : free.incidence.Atom => (atoms a).val) :=
    fun _ _ same => atoms.injective (Subtype.ext same)
  have member (a : free.incidence.Atom) : (atoms a).val ∈ C ↔ a ∈ B := by
    constructor
    · rintro h
      obtain ⟨b, inB, same⟩ := Finset.mem_image.mp h
      exact injective same ▸ inB
    · intro h
      exact Finset.mem_image.mpr ⟨a, h, rfl⟩
  have sourceAll (e : M.Edge) : M.SegmentIntact Finset.univ e := fun _ _ => Finset.mem_univ _
  have nativeAll (e : free.incidence.Edge) : free.incidence.SegmentIntact Finset.univ e := fun _ _ => Finset.mem_univ _
  have agrees (b : free.incidence.BondEdge) : b ∈ fresh ↔ bonds b ∈ old := by
    change b ∈ free.incidence.udIntactBondsBetween native Finset.univ B (Finset.univ \ B) ↔
      bonds b ∈ M.udIntactBondsBetween hbond Finset.univ C (Finset.univ \ C)
    rw [free.incidence.ud_mem_udIntactBondsBetween, M.ud_mem_udIntactBondsBetween,
      ← parents, ← children]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, sourceAll, nativeAll, and_true]
    change _ ↔ ((atoms (native.parentAtom b)).val ∈ C ∧ (atoms (native.childAtom b)).val ∉ C) ∨
      ((atoms (native.parentAtom b)).val ∉ C ∧ (atoms (native.childAtom b)).val ∈ C)
    rw [member, member]
  have outside (a : M.Atom) (inC : a ∈ C) : a ∉ A := by
    obtain ⟨b, _, same⟩ := Finset.mem_image.mp inC
    rw [← same]
    exact Finset.mem_compl.mp (of_decide_eq_true (atoms b).property)
  have retained (e : M.BondEdge) (present : e ∈ old) : ∃ b, bonds b = e := by
    have same := p1218_stageFour_isolated_component_membership M hbond Finset.univ A boundary
      ⟨hbond.parentAtom e, Finset.mem_univ _⟩ ⟨hbond.childAtom e, Finset.mem_univ _⟩
      (Relation.EqvGen.rel _ _ (Or.inl ⟨e.val, hbond.parentVia_endpoints e⟩))
    obtain ⟨cross, _⟩ := (M.ud_mem_udIntactBondsBetween hbond Finset.univ C (Finset.univ \ C) e).mp present
    apply (range e).mpr
    rcases cross with forward | backward
    · have parentOut := outside _ forward.1
      exact ⟨Finset.mem_compl.mpr parentOut,
        Finset.mem_compl.mpr (fun removed => parentOut (same.mpr removed))⟩
    · have childOut := outside _ backward.2
      exact ⟨Finset.mem_compl.mpr (fun removed => childOut (same.mp removed)),
        Finset.mem_compl.mpr childOut⟩
  have exactSet : old = fresh.map bonds := by
    ext e
    constructor
    · intro present
      obtain ⟨b, same⟩ := retained e present
      exact Finset.mem_map.mpr ⟨b, (agrees b).mpr (same.symm ▸ present), same⟩
    · intro present
      obtain ⟨b, inB, same⟩ := Finset.mem_map.mp present
      exact same ▸ (agrees b).mp inB
  change fresh.card = old.card
  rw [exactSet, Finset.card_map]

/-- Both original Stage 4 upper stopping conditions survive an actual
isolated removal, and hence the source-selected detached lower cleanup. -/
theorem p1218_isolated_actual_upper_terminal
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (terminal : ∀ B ⊆ U.upper, data.incidence.r106IsFullIn Finset.univ B → ∀ e : data.incidence.BondEdge,
      data.incidence.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ {e})
    (noIsolated : ∀ B ⊆ U.upper, B.Nonempty →
      data.incidence.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    (∀ B ⊆ W.upper, free.incidence.r106IsFullIn Finset.univ B → ∀ e : free.incidence.BondEdge,
      free.incidence.udIntactBondsBetween native Finset.univ B (Finset.univ \ B) ≠ {e}) ∧
    (∀ B ⊆ W.upper, B.Nonempty →
      free.incidence.udIntactBondsBetween native Finset.univ B (Finset.univ \ B) ≠ ∅) := by
  intro free W native
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  have upper (B : Finset free.incidence.Atom) (inside : B ⊆ W.upper) :
      B.image (fun a => (atoms a).val) ⊆ U.upper := by
    intro a member
    obtain ⟨b, inB, same⟩ := Finset.mem_image.mp member
    exact same ▸ (Finset.mem_filter.mp (inside inB)).2
  have degree (b : free.incidence.Atom) : free.incidence.degreeIn Finset.univ b =
      data.incidence.degreeIn Finset.univ (atoms b).val := by
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using
      p1218_actual_free_output_degree_sdiff data wf Aᶜ ∅ (Finset.empty_subset _) b
  constructor
  · intro B inside full e equal
    have count := p1218_isolated_actual_boundary_card data wf hbond A boundary B
    rw [equal, Finset.card_singleton] at count
    obtain ⟨original, sourceEq⟩ := Finset.card_eq_one.mp count.symm
    apply terminal (B.image (fun a => (atoms a).val)) (upper B inside) ?_ original sourceEq
    intro a member
    obtain ⟨b, inB, same⟩ := Finset.mem_image.mp member
    rw [← same]
    exact (degree b).symm.trans (full b inB)
  · intro B inside nonempty equal
    have count := p1218_isolated_actual_boundary_card data wf hbond A boundary B
    rw [equal, Finset.card_empty] at count
    exact noIsolated _ (upper B inside) (nonempty.image _) (Finset.card_eq_zero.mp count.symm)

end Boltzmann.Molecule.RawIncidence
