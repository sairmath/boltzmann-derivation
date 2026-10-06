module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputState
public import Boltzmann.Molecule.Cutting.Prop1218CurrentCutLaterState
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFullBudget
public import Boltzmann.Molecule.ComponentRestrictionPrecedes

/-!
# Original full components of an actual standalone fixed output

Every native substate has its original decoded degree. A full native
component therefore decodes to an all-degree-four original substate.
Original component closure and the actual parent-path decoder identify
its image with a whole original full component, entirely inside the fixed
selection. Distinct native full components have distinct original images.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents OvSegment.GeneralCutParent

/-- Every surviving degree of the actual fixed output equals the degree
in the literal decoded original substate, including O serial-pair effects. -/
theorem p1218_actual_fixed_state_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ false
    ∀ (B : Finset fixed.incidence.Atom) (a : fixed.incidence.Atom), a ∈ B →
      fixed.incidence.degreeIn B a =
        data.incidence.degreeIn (B.image (fun b => (atoms b).val)) (atoms a).val := by
  classical
  intro fixed atoms B a member
  let decode := fun b : fixed.incidence.Atom => (atoms b).val
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (b : fixed.incidence.Atom) : decode b ∈ A := by
    have side := (atoms b).property
    simpa only [decide_eq_false_iff_not, Finset.mem_compl, not_not] using side
  have inside : B.image decode ⊆ A := by
    intro b hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
    exact selected c
  have pullback : Finset.univ.filter (fun b => decode b ∈ B.image decode) = B := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro present
      obtain ⟨c, member, equal⟩ := Finset.mem_image.mp present
      exact injective equal ▸ member
    · intro present
      exact Finset.mem_image.mpr ⟨b, present, rfl⟩
  have state : A \ (A \ B.image decode) = B.image decode := by
    ext b
    simp only [Finset.mem_sdiff]
    constructor
    · intro hb
      by_contra absent
      exact hb.2 ⟨hb.1, absent⟩
    · intro hb
      exact ⟨inside hb, fun absent => absent.2 hb⟩
  have native := p1218_actual_output_state_degree data wf Aᶜ (B.image decode) false a
  change fixed.incidence.degreeIn (Finset.univ.filter (fun b => decode b ∈ B.image decode)) a = _
    at native
  rw [pullback] at native
  have survives : decode a ∈ A \ (A \ B.image decode) := by
    rw [state]
    exact Finset.mem_image.mpr ⟨a, member, rfl⟩
  have original := p1218_currentCut_degree_sdiff wf.linePathWellFormed wf.parentAcyclic
    regular A (A \ B.image decode) survives
  change (OvSegment.GeneralCutLinePath.generalCutIncidence wf.linePathWellFormed
      wf.parentAcyclic Aᶜ).degreeIn (A \ (A \ B.image decode)) (decode a) =
    data.incidence.degreeIn (A \ (A \ B.image decode)) (decode a) at original
  rw [state] at original
  have rawState := congrArg
    (fun T : Finset data.incidence.Atom =>
      (OvSegment.GeneralCutLinePath.generalCutIncidence wf.linePathWellFormed
        wf.parentAcyclic Aᶜ).degreeIn T (decode a)) state
  exact native.trans (rawState.symm.trans original)

/-- Every parent bond of either actual output decodes to a genuine nonempty
original parent path, including newly joined bonds through skipped O-atoms. -/
theorem p1218_actual_output_parent_original_path
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    let output := generalCutOutputData data wf A side
    let atoms := generalCutOutputAtomEquiv data wf A side
    ∀ a b : output.incidence.Atom, output.incidence.Parent a b →
      Relation.TransGen data.incidence.Parent (atoms a).val (atoms b).val := by
  intro output atoms a b parent
  let R := generalCutOutputRealization data wf A side
  have raw := (R.parent_iff (R.atomEquiv.symm a) (R.atomEquiv.symm b)).mp
    (by simpa only [Equiv.apply_symm_apply] using parent)
  exact generalCutRaw_parent_original_transGen wf.linePathWellFormed wf.parentAcyclic
    A (atoms a).val (atoms b).val raw

private theorem actual_output_same_component_original
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    let output := generalCutOutputData data wf A side
    let atoms := generalCutOutputAtomEquiv data wf A side
    ∀ a b : output.incidence.AtomIn Finset.univ,
      output.incidence.SameBondComponentWithin Finset.univ a b →
      data.incidence.SameBondComponentWithin Finset.univ
        ⟨(atoms a.val).val, Finset.mem_univ _⟩ ⟨(atoms b.val).val, Finset.mem_univ _⟩ := by
  intro output atoms a b same
  have path {x y : data.incidence.Atom} (walk : Relation.TransGen data.incidence.Parent x y) :
      data.incidence.SameBondComponentWithin Finset.univ
        ⟨x, Finset.mem_univ _⟩ ⟨y, Finset.mem_univ _⟩ := by
    induction walk with
    | single parent => exact Relation.EqvGen.rel _ _ (Or.inl parent)
    | tail _ parent ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl parent))
  induction same with
  | rel a b adjacent =>
      rcases adjacent with forward | backward
      · exact path (p1218_actual_output_parent_original_path data wf A side a.val b.val forward)
      · exact Relation.EqvGen.symm _ _
          (path (p1218_actual_output_parent_original_path data wf A side b.val a.val backward))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The component map uses the literal decoded atom. Newly joined bonds
map to original parent paths, without a false one-step bond reflection. -/
noncomputable def p1218_actual_fixed_component_original
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    (generalCutOutputData data wf Aᶜ false).incidence.BondComponent Finset.univ →
      data.incidence.BondComponent Finset.univ :=
  Quotient.lift (fun a => data.incidence.atomBondComponent Finset.univ
    ⟨(generalCutOutputAtomEquiv data wf Aᶜ false a.val).val, Finset.mem_univ _⟩)
    (by
      intro a b same
      exact (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
        (actual_output_same_component_original data wf Aᶜ false a b same))

/-- A full actual fixed component decodes to one whole original full
component inside the fixed selection. The equality is an equality of
literal atom sets, not merely their cardinalities. -/
theorem p1218_actual_fixed_full_component_atoms
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ false
    ∀ (c : fixed.incidence.BondComponent Finset.univ),
      (∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c,
        fixed.incidence.degreeIn Finset.univ a = 4) →
      let original := p1218_actual_fixed_component_original data wf A c
      (fixed.incidence.toyBondComponentAtoms Finset.univ c).image (fun a => (atoms a).val) =
        data.incidence.toyBondComponentAtoms Finset.univ original ∧
      (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ original,
        data.incidence.degreeIn Finset.univ a = 4) ∧
      data.incidence.toyBondComponentAtoms Finset.univ original ⊆ A := by
  classical
  intro fixed atoms c full original
  let wfFixed := generalCutOutputData_wellFormed data wf Aᶜ false
  let C := fixed.incidence.toyBondComponentAtoms Finset.univ c
  let decode := fun a : fixed.incidence.Atom => (atoms a).val
  let image := C.image decode
  let representative : fixed.incidence.AtomIn Finset.univ := Quotient.out c
  have rep_eq : fixed.incidence.atomBondComponent Finset.univ representative = c := Quotient.out_eq c
  have rep_mem : representative.val ∈ C :=
    (fixed.incidence.toy_mem_bondComponentAtoms Finset.univ c representative).mpr rep_eq
  have original_eq : data.incidence.atomBondComponent Finset.univ
      ⟨decode representative.val, Finset.mem_univ _⟩ = original :=
    congrArg (p1218_actual_fixed_component_original data wf A) rep_eq
  have allFour : data.incidence.AllDegreeFour image := by
    intro b member
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
    have native := p1218_degreeIn_eq_univ_of_global_component_subset
      wfFixed.linePathWellFormed (Finset.Subset.refl C) ha
    exact (p1218_actual_fixed_state_degree data wf regular A C a ha).symm.trans
      (native.trans (full a ha))
  have whole := data.incidence.toy_allDegreeFour_original_component wf.linePathWellFormed
    regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts allFour
    (Finset.mem_image.mpr ⟨representative.val, rep_mem, rfl⟩)
  change data.incidence.toyBondComponentAtoms Finset.univ
      (data.incidence.atomBondComponent Finset.univ ⟨decode representative.val, Finset.mem_univ _⟩)
        ⊆ image ∧ _ at whole
  rw [original_eq] at whole
  have same : image = data.incidence.toyBondComponentAtoms Finset.univ original := by
    apply Finset.Subset.antisymm ?_ whole.1
    intro b member
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
    apply (data.incidence.toy_mem_bondComponentAtoms Finset.univ original
      ⟨decode a, Finset.mem_univ _⟩).mpr
    exact congrArg (p1218_actual_fixed_component_original data wf A)
      ((fixed.incidence.toy_mem_bondComponentAtoms Finset.univ c
        ⟨a, Finset.mem_univ _⟩).mp ha)
  refine ⟨same, whole.2, ?_⟩
  intro a member
  rw [← same] at member
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
  have side := (atoms b).property
  simpa only [decide_eq_false_iff_not, Finset.mem_compl, not_not] using side

/-- The actual fixed-output full-component count injects into original
full components wholly contained in the fixed selection. -/
theorem p1218_actual_fixed_full_components_card_le
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let fixed := generalCutOutputData data wf Aᶜ false
    (Finset.univ.filter (fun c : fixed.incidence.BondComponent Finset.univ =>
      ∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c,
        fixed.incidence.degreeIn Finset.univ a = 4)).card ≤
    (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
        data.incidence.degreeIn Finset.univ a = 4) ∧
      data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card := by
  classical
  intro fixed
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ false
  let decode := fun a : fixed.incidence.Atom => (atoms a).val
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  apply Finset.card_le_card_of_injOn (p1218_actual_fixed_component_original data wf A)
  · intro c member
    have facts := p1218_actual_fixed_full_component_atoms data wf regular A c
      (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, facts.2⟩
  · intro c hc d hd equal
    have first := p1218_actual_fixed_full_component_atoms data wf regular A c
      (Finset.mem_filter.mp hc).2
    have second := p1218_actual_fixed_full_component_atoms data wf regular A d
      (Finset.mem_filter.mp hd).2
    have sets : fixed.incidence.toyBondComponentAtoms Finset.univ c =
        fixed.incidence.toyBondComponentAtoms Finset.univ d := by
      apply Finset.image_injective injective
      exact first.1.trans (equal ▸ second.1.symm)
    let representative : fixed.incidence.AtomIn Finset.univ := Quotient.out c
    have rep_eq : fixed.incidence.atomBondComponent Finset.univ representative = c := Quotient.out_eq c
    have rep_mem := (fixed.incidence.toy_mem_bondComponentAtoms Finset.univ c representative).mpr rep_eq
    rw [sets] at rep_mem
    exact rep_eq.symm.trans
      ((fixed.incidence.toy_mem_bondComponentAtoms Finset.univ d representative).mp rep_mem)

end Boltzmann.Molecule.RawIncidence
