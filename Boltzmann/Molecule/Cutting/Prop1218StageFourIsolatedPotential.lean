module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedStructure

/-!
# Disjoint component budgets for the actual isolated free remainder

Empty boundary makes removed membership constant along every original bond
component. Retained connectivity therefore cannot split within any layer.
Native components retain their original identities, and a native full whole
component has no removed original atoms needing a fullness assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Empty boundary makes removed membership constant in every induced component. -/
theorem p1218_stageFour_isolated_component_membership
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed) (S A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (a b : M.AtomIn S) (connected : M.SameBondComponentWithin S a b) :
    a.val ∈ A ↔ b.val ∈ A := by
  have next (x y : M.Atom) (adjacent : M.BondAdjacent x y) (member : x ∈ A) : y ∈ A := by
    by_contra outside
    apply p1218_stageFour_empty_boundary_isolated M hbond A boundary x member y
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩)
    rcases adjacent with ⟨edge, via⟩ | ⟨edge, via⟩
    · exact ⟨edge, fun _ _ => Finset.mem_univ _, Or.inl via⟩
    · exact ⟨edge, fun _ _ => Finset.mem_univ _, Or.inr via⟩
  induction connected with
  | rel a b adjacent => exact ⟨next _ _ adjacent, next _ _ adjacent.symm⟩
  | refl a => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first last => exact first.trans last

private theorem retained_layer_component_iff
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed) (S A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (a b : M.AtomIn (S \ A)) :
    M.SameBondComponentWithin (S \ A) a b ↔
      M.SameBondComponentWithin S
        ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
        ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩ := by
  constructor
  · intro connected
    induction connected with
    | rel a b edge => exact Relation.EqvGen.rel _ _ edge
    | refl a => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · have restrict : ∀ x y : M.AtomIn S, M.SameBondComponentWithin S x y →
        ∀ hx : x.val ∉ A, ∀ hy : y.val ∉ A,
        M.SameBondComponentWithin (S \ A)
          ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
          ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hy⟩⟩ := by
      intro x y connected
      induction connected with
      | rel x y edge => exact fun _ _ => Relation.EqvGen.rel _ _ edge
      | refl x => exact fun _ _ => Relation.EqvGen.refl _
      | symm x y _ ih => exact fun hx hy => Relation.EqvGen.symm _ _ (ih hy hx)
      | trans x y z first _ firstIH lastIH =>
          intro hx hz
          have hy : y.val ∉ A := fun member => hx ((p1218_stageFour_isolated_component_membership M hbond S A boundary x y first).mpr member)
          exact Relation.EqvGen.trans _ _ _ (firstIH hx hy) (lastIH hy hz)
    intro connected
    exact restrict _ _ connected (Finset.mem_sdiff.mp a.property).2 (Finset.mem_sdiff.mp b.property).2

/-- Exact connectivity in an actual retained layer, with the original
comparison constrained to the same original layer. -/
theorem p1218_stageFour_isolated_layer_component_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ S)
    ∀ a b : free.incidence.AtomIn B,
      free.incidence.SameBondComponentWithin B a b ↔
        data.incidence.SameBondComponentWithin S
          ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩
          ⟨(atoms b.val).val, (Finset.mem_filter.mp b.property).2⟩ := by
  classical
  intro free atoms B a b
  let M := data.incidence
  let lift (q : M.AtomIn (S \ A)) : free.incidence.Atom :=
    atoms.symm ⟨q.val, decide_eq_true (Finset.mem_compl.mpr (Finset.mem_sdiff.mp q.property).2)⟩
  have decode (q : M.AtomIn (S \ A)) : (atoms (lift q)).val = q.val :=
    congrArg Subtype.val (atoms.apply_symm_apply _)
  have lifted (q : M.AtomIn (S \ A)) : lift q ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (decode q).symm ▸ (Finset.mem_sdiff.mp q.property).1⟩
  constructor
  · intro path
    induction path with
    | rel a b edge =>
        apply Relation.EqvGen.rel
        rcases edge with forward | backward
        · exact Or.inl ((p1218_stageFour_isolated_parent_iff data wf hbond A boundary a.val b.val).mp forward)
        · exact Or.inr ((p1218_stageFour_isolated_parent_iff data wf hbond A boundary b.val a.val).mp backward)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · have backward : ∀ q r : M.AtomIn (S \ A), M.SameBondComponentWithin (S \ A) q r →
        free.incidence.SameBondComponentWithin B ⟨lift q, lifted q⟩ ⟨lift r, lifted r⟩ := by
      intro q r path
      induction path with
      | rel q r edge =>
          apply Relation.EqvGen.rel
          have parent (p s : M.AtomIn (S \ A)) (step : M.Parent p.val s.val) :
              free.incidence.Parent (lift p) (lift s) := by
            apply (p1218_stageFour_isolated_parent_iff data wf hbond A boundary (lift p) (lift s)).mpr
            change M.Parent (atoms (lift p)).val (atoms (lift s)).val
            rw [decode, decode]
            exact step
          exact edge.elim (fun step => Or.inl (parent q r step)) (fun step => Or.inr (parent r q step))
      | refl q => exact Relation.EqvGen.refl _
      | symm q r _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans q r s _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
    intro path
    let original (q : free.incidence.AtomIn B) : M.AtomIn (S \ A) :=
      ⟨(atoms q.val).val, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp q.property).2,
        Finset.mem_compl.mp (of_decide_eq_true (atoms q.val).property)⟩⟩
    have firstEq : lift (original a) = a.val := atoms.injective (Subtype.ext (decode (original a)))
    have lastEq : lift (original b) = b.val := atoms.injective (Subtype.ext (decode (original b)))
    have connected := backward (original a) (original b)
      ((retained_layer_component_iff M hbond S A boundary (original a) (original b)).mpr path)
    simpa only [firstEq, lastEq] using connected

/-- The native layer-component injection is induced by the literal atom
decoder, so distinct actual upper components retain distinct original
upper-component identities. -/
noncomputable def p1218_stageFour_isolated_layer_component_original
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    free.incidence.BondComponent (Finset.univ.filter (fun a => (atoms a).val ∈ S)) ↪
      data.incidence.BondComponent S := by
  classical
  intro free atoms
  let B := Finset.univ.filter (fun a => (atoms a).val ∈ S)
  let map : free.incidence.BondComponent B → data.incidence.BondComponent S :=
    Quotient.lift (fun a => data.incidence.atomBondComponent S
      ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩)
      (by
        intro a b connected
        exact (data.incidence.bondComponentMk_eq_iff S _ _).mpr
          ((p1218_stageFour_isolated_layer_component_iff data wf hbond S A boundary a b).mp connected))
  refine ⟨map, ?_⟩
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro a b equal
  apply (free.incidence.bondComponentMk_eq_iff B a b).mpr
  apply (p1218_stageFour_isolated_layer_component_iff data wf hbond S A boundary a b).mpr
  exact (data.incidence.bondComponentMk_eq_iff S _ _).mp equal

private theorem isolated_whole_component_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    ∀ a b : free.incidence.AtomIn Finset.univ,
      free.incidence.SameBondComponentWithin Finset.univ a b ↔
        data.incidence.SameBondComponentWithin Finset.univ
          ⟨(atoms a.val).val, Finset.mem_univ _⟩ ⟨(atoms b.val).val, Finset.mem_univ _⟩ := by
  intro free atoms a b
  let B := Finset.univ.filter (fun a : free.incidence.Atom =>
    (atoms a).val ∈ (Finset.univ : Finset data.incidence.Atom))
  have all (q : free.incidence.Atom) : q ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have result := p1218_stageFour_isolated_layer_component_iff data wf hbond Finset.univ A boundary
    ⟨a.val, all a.val⟩ ⟨b.val, all b.val⟩
  constructor
  · intro connected
    apply result.mp
    exact toy_sameBondComponent_mono (fun q _ => all q) connected
  · intro connected
    exact toy_sameBondComponent_mono (Finset.subset_univ B) (result.mpr connected)

/-- Literal original identity of each actual isolated whole component. -/
noncomputable def p1218_stageFour_isolated_component_original
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    (generalCutOutputData data wf Aᶜ true).incidence.BondComponent Finset.univ ↪
      data.incidence.BondComponent Finset.univ := by
  let free := generalCutOutputData data wf Aᶜ true
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  let map : free.incidence.BondComponent Finset.univ → data.incidence.BondComponent Finset.univ :=
    Quotient.lift (fun a => data.incidence.atomBondComponent Finset.univ
      ⟨(atoms a.val).val, Finset.mem_univ _⟩)
      (by
        intro a b connected
        exact (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
          ((isolated_whole_component_iff data wf hbond A boundary a b).mp connected))
  refine ⟨map, ?_⟩
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro a b equal
  apply (free.incidence.bondComponentMk_eq_iff Finset.univ a b).mpr
  apply (isolated_whole_component_iff data wf hbond A boundary a b).mpr
  exact (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mp equal

/-- A full native free component has its literal original full component,
and that original component is not wholly contained in the removed set. -/
theorem p1218_stageFour_isolated_full_component_original
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let components := p1218_stageFour_isolated_component_original data wf hbond A boundary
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
  have outside (a : M.Atom) (member : a ∈ M.toyBondComponentAtoms Finset.univ (components c)) :
      a ∉ A := by
    let r : free.incidence.AtomIn Finset.univ := Quotient.out c
    have decoded : M.atomBondComponent Finset.univ ⟨(atoms r.val).val, Finset.mem_univ _⟩ = components c :=
      (component r.val).symm.trans (congrArg components (Quotient.out_eq c))
    have original : M.atomBondComponent Finset.univ ⟨a, Finset.mem_univ _⟩ = components c :=
      (M.toy_mem_bondComponentAtoms Finset.univ (components c) ⟨a, Finset.mem_univ _⟩).mp member
    have path := (M.bondComponentMk_eq_iff Finset.univ _ _).mp (original.trans decoded.symm)
    have same := p1218_stageFour_isolated_component_membership M hbond Finset.univ A boundary _ _ path
    exact fun removed => (Finset.mem_compl.mp (of_decide_eq_true (atoms r.val).property)) (same.mp removed)
  constructor
  · intro a member
    have removed : a ∉ A := outside a member
    let b := atoms.symm ⟨a, decide_eq_true (Finset.mem_compl.mpr removed)⟩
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
private theorem isolated_full_components_card_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4)).card ≤
    (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4) ∧
      ¬ data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card := by
  classical
  intro free
  let components := p1218_stageFour_isolated_component_original data wf hbond A boundary
  apply Finset.card_le_card_of_injOn components
  · intro c member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      p1218_stageFour_isolated_full_component_original data wf hbond A boundary c (Finset.mem_filter.mp member).2⟩
  · intro c _ d _ equal
    exact components.injective equal

/-- Source full components wholly removed and full components of the
actual free remainder share a single disjoint original-component budget.
This is the one-step potential inequality needed for cumulative Four
charging; it does not repeatedly charge the whole original count. -/
theorem p1218_stageFour_isolated_full_component_potential
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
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
  have retained := isolated_full_components_card_le data wf hbond A boundary
  exact (Nat.add_le_add_left retained _).trans partition.le

/-- Isolated removal consumes no UD-boundary counter and cannot increase
the number of actual upper components. -/
theorem p1218_stageFour_isolated_upper_component_potential
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    Fintype.card (free.incidence.BondComponent W.upper) ≤
      Fintype.card (data.incidence.BondComponent U.upper) := by
  exact Fintype.card_le_of_embedding
    (p1218_stageFour_isolated_layer_component_original data wf hbond U.upper A boundary)

end Boltzmann.Molecule.RawIncidence
