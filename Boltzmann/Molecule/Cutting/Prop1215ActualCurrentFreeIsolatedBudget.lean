module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeComponentCount
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry
public import Boltzmann.Molecule.Cutting.LayerSelection

/-!
# Actual full components charge only to the original isolated family

Let J be a union of original K components. In current state S, no surviving
J atom is bonded to a surviving Z atom. Any full native component after
actual free selection of S intersect J absorbs its whole original K
component. An original bond to Z would either meet a removed atom, creating
a fixed port, or contradict current separation. Hence each full native
component charges to a distinct original K component with no bond to Z.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem free_parent_lift
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    ∀ a b : free.incidence.Atom,
      data.incidence.Parent (atoms a).val (atoms b).val → free.incidence.Parent a b := by
  intro free atoms a b parent
  let hbond := wf.linePathWellFormed.bondOrientation
  let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
  obtain ⟨e, via⟩ := parent
  let original : data.incidence.BondEdge := ⟨e, via.1⟩
  have first := hbond.eq_parentAtom_of_parentVia via
  have last := hbond.eq_childAtom_of_parentVia via
  obtain ⟨bond, _, _, p, q⟩ := p1218_actual_free_selected_bond data wf hbond A original
    (first ▸ of_decide_eq_true (atoms a).property) (last ▸ of_decide_eq_true (atoms b).property)
  have pEq : native.parentAtom bond = a := atoms.injective (Subtype.ext (p.trans first.symm))
  have qEq : native.childAtom bond = b := atoms.injective (Subtype.ext (q.trans last.symm))
  rw [← pEq, ← qEq]
  exact ⟨bond.val, native.parentVia_endpoints bond⟩

/-- A component-closed original selection and current separation give
the precise original isolated-component charge, including original bonds
to atoms already removed from the current state. -/
theorem q1215_actual_current_free_isolated_components_le
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S J K Z : Finset data.incidence.Atom) (regionInside : J ⊆ K)
    (closed : ∀ x ∈ J, ∀ y ∈ K, data.incidence.BondAdjacent x y → y ∈ J)
    (separated : ∀ x ∈ S ∩ J, ∀ y ∈ S ∩ Z, ¬ data.incidence.BondAdjacent x y) :
    let A := S ∩ J
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4)).card ≤ data.incidence.layerSelectionIsolatedComponentNumber K Z := by
  intro A fixed atoms B free
  have inside : A ⊆ S := Finset.inter_subset_left
  let M := data.incidence
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let freeAtoms := generalCutOutputAtomEquiv fixed wfFixed B true
  let hbond := wf.linePathWellFormed.bondOrientation
  let freeToFixed : free.incidence.Atom ≃ fixed.incidence.AtomIn B :=
    Equiv.ofBijective (fun a : free.incidence.Atom =>
      (⟨(freeAtoms a).val, of_decide_eq_true (freeAtoms a).property⟩ : fixed.incidence.AtomIn B)) (by
      constructor
      · intro a b equal
        have same : (freeAtoms a).val = (freeAtoms b).val :=
          congrArg (fun x : fixed.incidence.AtomIn B => x.val) equal
        exact freeAtoms.injective (Subtype.ext same)
      · intro a
        refine ⟨freeAtoms.symm ⟨a.val, decide_eq_true a.property⟩, ?_⟩
        apply Subtype.ext
        change (freeAtoms (freeAtoms.symm ⟨a.val, decide_eq_true a.property⟩)).val = a.val
        exact congrArg Subtype.val (freeAtoms.apply_symm_apply _))
  let equiv : free.incidence.Atom ≃ M.AtomIn A :=
    freeToFixed.trans (p1218_actual_fixed_atomIn_equiv data wf S A inside)
  have degrees (a : free.incidence.Atom) :
      free.incidence.degreeIn Finset.univ a = M.degreeIn S (equiv a).val := by
    have first := p1218_actual_free_output_degree_sdiff fixed wfFixed B ∅ (Finset.empty_subset _) a
    have last := p1218_actual_fixed_degree_sdiff data wf regular S ∅ (freeAtoms a).val
      (Finset.notMem_empty _)
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at first last
    exact first.trans last
  have adjacent (a b : free.incidence.Atom)
      (four : free.incidence.degreeIn Finset.univ a = 4)
      (edge : M.BondAdjacent (equiv a).val (equiv b).val) : free.incidence.BondAdjacent a b := by
    have originalFour : M.degreeIn S (equiv a).val = 4 := (degrees a).symm.trans four
    rcases edge with ⟨e, via⟩ | ⟨e, via⟩
    · let original : M.BondEdge := ⟨e, via.1⟩
      have owner : M.portAtom (hbond.portOnSide original .bottom) = (equiv a).val :=
        (hbond.eq_parentAtom_of_parentVia via).symm
      have intact := M.segmentIntact_of_degreeIn_eq_four wf.linePathWellFormed
        wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts originalFour owner
      rw [hbond.portEdge_portOnSide] at intact
      have nativeParent : fixed.incidence.Parent (freeAtoms a).val (freeAtoms b).val :=
        (p1218_actual_fixed_parent_intact_iff data wf regular hbond S _ _).mpr ⟨e, intact, via⟩
      exact Or.inl (free_parent_lift fixed wfFixed B a b nativeParent)
    · let original : M.BondEdge := ⟨e, via.1⟩
      have owner : M.portAtom (hbond.portOnSide original .top) = (equiv a).val :=
        (hbond.eq_childAtom_of_parentVia via).symm
      have intact := M.segmentIntact_of_degreeIn_eq_four wf.linePathWellFormed
        wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts originalFour owner
      rw [hbond.portEdge_portOnSide] at intact
      have nativeParent : fixed.incidence.Parent (freeAtoms b).val (freeAtoms a).val :=
        (p1218_actual_fixed_parent_intact_iff data wf regular hbond S _ _).mpr ⟨e, intact, via⟩
      exact Or.inr (free_parent_lift fixed wfFixed B b a nativeParent)
  have neighbor_survives (a : free.incidence.Atom)
      (four : free.incidence.degreeIn Finset.univ a = 4) {b : M.Atom}
      (edge : M.BondAdjacent (equiv a).val b) : b ∈ S := by
    by_contra missing
    have fixedPort := M.r106_fixedPortsIn_nonempty_of_bondAdjacent wf.linePathWellFormed edge missing
    have positive := Finset.card_pos.mpr fixedPort
    have originalFour := (degrees a).symm.trans four
    have total := M.degreeIn_add_card_fixedPortsIn wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      S (equiv a).val
    omega
  let decoded (a : free.incidence.Atom) : M.AtomIn K :=
    ⟨(equiv a).val, regionInside (Finset.mem_inter.mp (equiv a).property).2⟩
  let rep (c : free.incidence.BondComponent Finset.univ) : free.incidence.AtomIn Finset.univ :=
    Quotient.out c
  have repEq (c : free.incidence.BondComponent Finset.univ) :
      free.incidence.atomBondComponent Finset.univ (rep c) = c := Quotient.out_eq c
  have repMem (c : free.incidence.BondComponent Finset.univ) :
      (rep c).val ∈ free.incidence.toyBondComponentAtoms Finset.univ c :=
    (free.incidence.toy_mem_bondComponentAtoms Finset.univ c (rep c)).mpr (repEq c)
  let map (c : free.incidence.BondComponent Finset.univ) : M.BondComponent K :=
    M.atomBondComponent K (decoded (rep c).val)
  let occupied (c : free.incidence.BondComponent Finset.univ) (x : M.AtomIn K) : Prop :=
    ∃ a : free.incidence.Atom, decoded a = x ∧ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c
  have closure (c : free.incidence.BondComponent Finset.univ)
      (full : ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4)
      (x y : M.AtomIn K) (connected : M.SameBondComponentWithin K x y) :
      occupied c x ↔ occupied c y := by
    have step (x y : M.AtomIn K) (edge : M.BondAdjacent x.val y.val)
        (present : occupied c x) : occupied c y := by
      obtain ⟨a, decodedA, member⟩ := present
      have aEq : (equiv a).val = x.val := congrArg Subtype.val decodedA
      have ySurvives : y.val ∈ S := neighbor_survives a (full a member) (by rwa [aEq])
      have ySelected : y.val ∈ J := closed (equiv a).val
        (Finset.mem_inter.mp (equiv a).property).2 y.val y.property (by rwa [aEq])
      let originalB : M.AtomIn A := ⟨y.val, Finset.mem_inter.mpr ⟨ySurvives, ySelected⟩⟩
      let b := equiv.symm originalB
      have bEq : (equiv b).val = y.val := congrArg Subtype.val (equiv.apply_symm_apply originalB)
      have lifted := adjacent a b (full a member) (by rw [aEq, bEq]; exact edge)
      have same := (free.incidence.bondComponentMk_eq_iff Finset.univ
        ⟨a, Finset.mem_univ _⟩ ⟨b, Finset.mem_univ _⟩).mpr
          (Relation.EqvGen.rel _ _ lifted)
      refine ⟨b, Subtype.ext bEq, ?_⟩
      exact (free.incidence.toy_mem_bondComponentAtoms Finset.univ c
        ⟨b, Finset.mem_univ _⟩).mpr
          (same.symm.trans ((free.incidence.toy_mem_bondComponentAtoms Finset.univ c _).mp member))
    induction connected with
    | rel x y edge => exact ⟨step x y edge, step y x edge.symm⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first last => exact first.trans last
  have bound : (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4)).card ≤
      (Finset.univ.filter (fun c : M.BondComponent K =>
        ∀ x ∈ M.componentOfClass K c, ∀ y ∈ Z, ¬ M.BondAdjacent x y)).card := by
    apply Finset.card_le_card_of_injOn map
    · intro c hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro x xMember y yMember edge
      obtain ⟨xInside, xClass⟩ := (M.mem_componentOfClass K (map c) x).mp xMember
      have connected := (M.bondComponentMk_eq_iff K (decoded (rep c).val)
        ⟨x, xInside⟩).mp xClass.symm
      have reached := (closure c (Finset.mem_filter.mp hc).2
        (decoded (rep c).val) ⟨x, xInside⟩ connected).mp ⟨(rep c).val, rfl, repMem c⟩
      obtain ⟨a, decodedA, member⟩ := reached
      have aEq : (equiv a).val = x := congrArg (fun z : M.AtomIn K => z.val) decodedA
      have ySurvives := neighbor_survives a ((Finset.mem_filter.mp hc).2 a member) (by rwa [aEq])
      exact separated (equiv a).val (equiv a).property y (Finset.mem_inter.mpr ⟨ySurvives, yMember⟩)
        (by rwa [aEq])
    · intro c hc d _hd equal
      have connected := (M.bondComponentMk_eq_iff K _ _).mp equal
      have reached := (closure c (Finset.mem_filter.mp hc).2
        (decoded (rep c).val) (decoded (rep d).val) connected).mp ⟨(rep c).val, rfl, repMem c⟩
      obtain ⟨a, decodedA, member⟩ := reached
      have same : a = (rep d).val := equiv.injective (Subtype.ext (congrArg (fun x : M.AtomIn K => x.val) decodedA))
      rw [same] at member
      exact ((free.incidence.toy_mem_bondComponentAtoms Finset.univ c (rep d)).mp member).symm.trans
        (repEq d)
  exact bound

end Boltzmann.Molecule.RawIncidence
