module

public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph
public import Boltzmann.Molecule.Cutting.ToyLayerPaperStatement
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification
public import Boltzmann.Molecule.Cutting.ToyCutOperationReader


/-!
# Literal paired bonds in the actual selected free window

The original edge-copy and port decoders identify every native retained
bond with its original bond, in both directions. Their cross-bond restriction
preserves both endpoints and lower-induced connectivity. The complete paired
carrier is consequently equivalent to the original Section 11.24 paired
carrier, with exact cardinality and original phase/time readback.

No fullness, C-only, NoTwo, tree, upper-incidence, physical-support or numerical
hypothesis is required. Region containment in the selected window is proved
at the final actual-layer specialization. This transfers the existing retained
proportion bound; it does not assert the coefficient-one statement of 11.24
or a complete forest cutting execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed)
  (A : Finset data.incidence.Atom)

private abbrev native := data.toyCutOutput wf A true
private abbrev nativeWF := data.toyCutOutput_wellFormed wf A true
private abbrev nativeOrientation := (nativeWF data wf A).bondOrientation
private abbrev atoms := data.toyCutOutputAtoms wf A true
private abbrev ports := data.toyCutOutputPorts wf A true
private abbrev oldEdge := data.toyCutOutputEdgeOriginal wf A true

private theorem oldEdge_injective : Function.Injective (oldEdge data wf A) := by
  intro e f same
  let edges := data.incidence.toyCutOutputEdgeEquiv A (data.toyCutLayers wf A)
    (data.toyCutLinks wf A) (data.toyCutData_wellFormed wf A) true
  apply edges.injective
  apply Subtype.ext
  apply (data.incidence.toyCutEdgeEquiv A).injective
  apply Subtype.ext
  apply Prod.ext same
  exact (edges e).property.trans (edges f).property.symm

private theorem bond_original_form (b : (native data wf A).incidence.BondEdge) :
    data.incidence.edgeForm (oldEdge data wf A b.val) = .bond := by
  let h := nativeOrientation data wf A
  have incident (side : Side) :
      data.incidence.EdgeAtAtomOnSide
        ((atoms data wf A ((native data wf A).incidence.portAtom (h.portOnSide b side))).val)
        side (oldEdge data wf A b.val) := by
    have read := data.toyCutOutput_port_incidence wf A true (h.portOnSide b side)
    apply (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    refine ⟨(ports data wf A (h.portOnSide b side)).val, read.1.symm,
      read.2.1.symm.trans (h.portSide_portOnSide b side), ?_⟩
    exact read.2.2.symm.trans (congrArg (oldEdge data wf A) (h.portEdge_portOnSide b side))
  exact wf.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
    (incident .bottom) (incident .top)

private def originalBondEmbedding :
    (native data wf A).incidence.BondEdge ↪ data.incidence.BondEdge where
  toFun b := ⟨oldEdge data wf A b.val, bond_original_form data wf A b⟩
  inj' _ _ same := Subtype.ext (oldEdge_injective data wf A (congrArg Subtype.val same))

private theorem bond_port_decode (b : (native data wf A).incidence.BondEdge) (side : Side) :
    (ports data wf A ((nativeOrientation data wf A).portOnSide b side)).val =
      wf.bondOrientation.portOnSide (originalBondEmbedding data wf A b) side := by
  have read := data.toyCutOutput_port_incidence wf A true
    ((nativeOrientation data wf A).portOnSide b side)
  apply wf.bondOrientation.eq_portOnSide
  · exact read.2.2.symm.trans (congrArg (oldEdge data wf A)
      ((nativeOrientation data wf A).portEdge_portOnSide b side))
  · exact read.2.1.symm.trans ((nativeOrientation data wf A).portSide_portOnSide b side)

private theorem bond_parent_decode (b : (native data wf A).incidence.BondEdge) :
    (atoms data wf A ((nativeOrientation data wf A).parentAtom b)).val =
      wf.bondOrientation.parentAtom (originalBondEmbedding data wf A b) := by
  exact (data.toyCutOutput_port_incidence wf A true
    ((nativeOrientation data wf A).portOnSide b .bottom)).1.trans
      (congrArg data.incidence.portAtom (bond_port_decode data wf A b .bottom))

private theorem bond_child_decode (b : (native data wf A).incidence.BondEdge) :
    (atoms data wf A ((nativeOrientation data wf A).childAtom b)).val =
      wf.bondOrientation.childAtom (originalBondEmbedding data wf A b) := by
  exact (data.toyCutOutput_port_incidence wf A true
    ((nativeOrientation data wf A).portOnSide b .top)).1.trans
      (congrArg data.incidence.portAtom (bond_port_decode data wf A b .top))

private theorem selected_bond_exists (e : data.incidence.BondEdge)
    (hp : wf.bondOrientation.parentAtom e ∈ A)
    (hc : wf.bondOrientation.childAtom e ∈ A) :
    ∃ b, originalBondEmbedding data wf A b = e := by
  let h := wf.bondOrientation
  let p := h.portOnSide e .bottom
  let q := h.portOnSide e .top
  let p' := (ports data wf A).symm ⟨p, by exact decide_eq_true hp⟩
  let q' := (ports data wf A).symm ⟨q, by exact decide_eq_true hc⟩
  have pd : (ports data wf A p').val = p := congrArg Subtype.val ((ports data wf A).apply_symm_apply _)
  have qd : (ports data wf A q').val = q := congrArg Subtype.val ((ports data wf A).apply_symm_apply _)
  have ps : (native data wf A).incidence.portSide p' = .bottom :=
    (data.toyCutOutput_port_incidence wf A true p').2.1.trans
      ((congrArg data.incidence.portSide pd).trans (h.portSide_portOnSide e .bottom))
  have qs : (native data wf A).incidence.portSide q' = .top :=
    (data.toyCutOutput_port_incidence wf A true q').2.1.trans
      ((congrArg data.incidence.portSide qd).trans (h.portSide_portOnSide e .top))
  have same : (native data wf A).incidence.portEdge p' = (native data wf A).incidence.portEdge q' := by
    apply (data.toyCutOutput_portEdge_eq_iff wf A true p' q').mpr
    rw [pd, qd]
    exact (h.portEdge_portOnSide e .bottom).trans (h.portEdge_portOnSide e .top).symm
  have form := (nativeWF data wf A).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
    (((native data wf A).incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p', rfl, ps, rfl⟩)
    (((native data wf A).incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q', rfl, qs, same.symm⟩)
  refine ⟨⟨(native data wf A).incidence.portEdge p', form⟩, Subtype.ext ?_⟩
  exact (data.toyCutOutput_port_incidence wf A true p').2.2.trans
    ((congrArg data.incidence.portEdge pd).trans (h.portEdge_portOnSide e .bottom))

/-- The original atom carrier inside the actual free window. -/
def toyNativeWindowRegion (B : Finset data.incidence.Atom) :
    Finset (native data wf A).incidence.Atom :=
  Finset.univ.filter fun a => (atoms data wf A a).val ∈ B

private theorem mem_region (B : Finset data.incidence.Atom) (a : (native data wf A).incidence.Atom) :
    a ∈ toyNativeWindowRegion data wf A B ↔ (atoms data wf A a).val ∈ B := by
  simp only [toyNativeWindowRegion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Literal original cross bonds correspond to actual native cross bonds,
with no replacement of the edge carrier by its cardinality. -/
def toyNativeWindowCrossEquiv (U D : Finset data.incidence.Atom)
    (hUA : U ⊆ A) (hDA : D ⊆ A) :
    ↥((native data wf A).incidence.toyCrossBonds (nativeOrientation data wf A)
      (toyNativeWindowRegion data wf A U) (toyNativeWindowRegion data wf A D)) ≃
      ↥(data.incidence.toyCrossBonds wf.bondOrientation U D) :=
  Equiv.ofBijective (fun b => ⟨originalBondEmbedding data wf A b.val, by
    have endpoints := ((native data wf A).incidence.mem_toyCrossBonds _ _ _ _).mp b.property
    apply (data.incidence.mem_toyCrossBonds _ _ _ _).mpr
    exact ⟨(bond_parent_decode data wf A b.val) ▸ ((mem_region data wf A U _).mp endpoints.1),
      (bond_child_decode data wf A b.val) ▸ ((mem_region data wf A D _).mp endpoints.2)⟩⟩) (by
    constructor
    · intro b c same
      exact Subtype.ext ((originalBondEmbedding data wf A).injective (congrArg Subtype.val same))
    · intro e
      have endpoints := (data.incidence.mem_toyCrossBonds _ _ _ _).mp e.property
      obtain ⟨b, hb⟩ := selected_bond_exists data wf A e.val (hUA endpoints.1) (hDA endpoints.2)
      refine ⟨⟨b, ((native data wf A).incidence.mem_toyCrossBonds _ _ _ _).mpr ⟨?_, ?_⟩⟩,
        Subtype.ext hb⟩
      · apply (mem_region data wf A U _).mpr
        rw [bond_parent_decode, hb]
        exact endpoints.1
      · apply (mem_region data wf A D _).mpr
        rw [bond_child_decode, hb]
        exact endpoints.2)


/-- Both endpoint identities of every cross bond are retained. -/
theorem toyNativeWindowCrossEquiv_endpoints (U D : Finset data.incidence.Atom)
    (hUA : U ⊆ A) (hDA : D ⊆ A)
    (b : ↥((native data wf A).incidence.toyCrossBonds (nativeOrientation data wf A)
      (toyNativeWindowRegion data wf A U) (toyNativeWindowRegion data wf A D))) :
    (atoms data wf A ((nativeOrientation data wf A).parentAtom b.val)).val =
      wf.bondOrientation.parentAtom (toyNativeWindowCrossEquiv data wf A U D hUA hDA b).val ∧
    (atoms data wf A ((nativeOrientation data wf A).childAtom b.val)).val =
      wf.bondOrientation.childAtom (toyNativeWindowCrossEquiv data wf A U D hUA hDA b).val :=
  ⟨bond_parent_decode data wf A b.val, bond_child_decode data wf A b.val⟩

private def regionAtomEquiv (D : Finset data.incidence.Atom) (hDA : D ⊆ A) :
    (native data wf A).incidence.AtomIn (toyNativeWindowRegion data wf A D) ≃
      data.incidence.AtomIn D where
  toFun a := ⟨(atoms data wf A a.val).val, (mem_region data wf A D a.val).mp a.property⟩
  invFun a := ⟨(atoms data wf A).symm ⟨a.val, decide_eq_true (hDA a.property)⟩, by
    apply (mem_region data wf A D _).mpr
    rw [Equiv.apply_symm_apply]
    exact a.property⟩
  left_inv a := by
    apply Subtype.ext
    exact (atoms data wf A).symm_apply_apply a.val
  right_inv a := by
    apply Subtype.ext
    change (atoms data wf A ((atoms data wf A).symm ⟨a.val, _⟩)).val = a.val
    exact congrArg Subtype.val ((atoms data wf A).apply_symm_apply _)

private def regionGraphIso (D : Finset data.incidence.Atom) (hDA : D ⊆ A) :
    (native data wf A).incidence.bondSimpleGraph (toyNativeWindowRegion data wf A D) ≃g
      data.incidence.bondSimpleGraph D where
  toEquiv := regionAtomEquiv data wf A D hDA
  map_rel_iff' := by
    intro a b
    rw [RawIncidence.bondSimpleGraph_adj, RawIncidence.bondSimpleGraph_adj,
      (regionAtomEquiv data wf A D hDA).injective.ne_iff]
    change (a ≠ b ∧ (data.incidence.Parent (atoms data wf A a.val).val (atoms data wf A b.val).val ∨
      data.incidence.Parent (atoms data wf A b.val).val (atoms data wf A a.val).val)) ↔ _
    rw [← data.toyCutOutput_parent wf A true, ← data.toyCutOutput_parent wf A true]
    rfl

private theorem region_sameComponent (D : Finset data.incidence.Atom) (hDA : D ⊆ A)
    (a b : (native data wf A).incidence.AtomIn (toyNativeWindowRegion data wf A D)) :
    (native data wf A).incidence.SameBondComponentWithin (toyNativeWindowRegion data wf A D) a b ↔
      data.incidence.SameBondComponentWithin D
        (regionAtomEquiv data wf A D hDA a) (regionAtomEquiv data wf A D hDA b) := by
  rw [← (native data wf A).incidence.bondSimpleGraph_reachable_iff,
    ← data.incidence.bondSimpleGraph_reachable_iff]
  exact (regionGraphIso data wf A D hDA).reachable_iff.symm

/-- The actual lower-component relation is reflected as well as preserved;
this does not replace it with connectivity in the entire selected window. -/
theorem toyNativeWindowCrossEquiv_lowerComponent (U D : Finset data.incidence.Atom)
    (hUA : U ⊆ A) (hDA : D ⊆ A)
    (b c : ↥((native data wf A).incidence.toyCrossBonds (nativeOrientation data wf A)
      (toyNativeWindowRegion data wf A U) (toyNativeWindowRegion data wf A D))) :
    let hb := (((native data wf A).incidence.mem_toyCrossBonds _ _ _ _).mp b.property).2
    let hc := (((native data wf A).incidence.mem_toyCrossBonds _ _ _ _).mp c.property).2
    let eb := toyNativeWindowCrossEquiv data wf A U D hUA hDA b
    let ec := toyNativeWindowCrossEquiv data wf A U D hUA hDA c
    let heb := ((data.incidence.mem_toyCrossBonds _ _ _ _).mp eb.property).2
    let hec := ((data.incidence.mem_toyCrossBonds _ _ _ _).mp ec.property).2
    (native data wf A).incidence.SameBondComponentWithin (toyNativeWindowRegion data wf A D)
      ⟨(nativeOrientation data wf A).childAtom b.val, hb⟩
      ⟨(nativeOrientation data wf A).childAtom c.val, hc⟩ ↔
    data.incidence.SameBondComponentWithin D
      ⟨wf.bondOrientation.childAtom eb.val, heb⟩
      ⟨wf.bondOrientation.childAtom ec.val, hec⟩ := by
  dsimp only
  have bEq := (toyNativeWindowCrossEquiv_endpoints data wf A U D hUA hDA b).2
  have cEq := (toyNativeWindowCrossEquiv_endpoints data wf A U D hUA hDA c).2
  refine (region_sameComponent data wf A D hDA _ _).trans ?_
  exact Iff.of_eq (congrArg₂ (data.incidence.SameBondComponentWithin D)
    (Subtype.ext bEq) (Subtype.ext cEq))


/-- Actual native cross bonds admitting a different native partner within
exactly the original selected lower region, on the same free-window output. -/
def toyNativeWindowPairedCrossBonds (lower upper : AtomLayer data.layers.bounds) :
    Finset (native data wf A).incidence.BondEdge :=
  let U := toyNativeWindowRegion data wf A (data.layers.toyUpperAtoms lower upper)
  let D := toyNativeWindowRegion data wf A (data.layers.atomsAt lower)
  let h := nativeOrientation data wf A
  ((native data wf A).incidence.toyCrossBonds h U D).filter fun b =>
    ∃ hbD : h.childAtom b ∈ D,
      ∃ c ∈ (native data wf A).incidence.toyCrossBonds h U D, c ≠ b ∧
        ∃ hcD : h.childAtom c ∈ D,
          (native data wf A).incidence.SameBondComponentWithin D
            ⟨h.childAtom b, hbD⟩ ⟨h.childAtom c, hcD⟩

private theorem paired_iff (lower upper : AtomLayer data.layers.bounds)
    (hUA : data.layers.toyUpperAtoms lower upper ⊆ A) (hDA : data.layers.atomsAt lower ⊆ A)
    (b : ↥((native data wf A).incidence.toyCrossBonds (nativeOrientation data wf A)
      (toyNativeWindowRegion data wf A (data.layers.toyUpperAtoms lower upper))
      (toyNativeWindowRegion data wf A (data.layers.atomsAt lower)))) :
    b.val ∈ toyNativeWindowPairedCrossBonds data wf A lower upper ↔
      (toyNativeWindowCrossEquiv data wf A _ _ hUA hDA b).val ∈
        data.layers.toyPairedCrossBonds wf.bondOrientation lower upper := by
  let E := toyNativeWindowCrossEquiv data wf A _ _ hUA hDA
  constructor
  · intro member
    obtain ⟨_, hbD, c, hc, hne, hcD, same⟩ := Finset.mem_filter.mp member
    let c' := (⟨c, hc⟩ : ↥((native data wf A).incidence.toyCrossBonds (nativeOrientation data wf A)
      (toyNativeWindowRegion data wf A (data.layers.toyUpperAtoms lower upper))
      (toyNativeWindowRegion data wf A (data.layers.atomsAt lower))))
    refine Finset.mem_filter.mpr ⟨(E b).property,
      ((data.incidence.mem_toyCrossBonds _ _ _ _).mp (E b).property).2,
      (E c').val, (E c').property, ?_,
      ((data.incidence.mem_toyCrossBonds _ _ _ _).mp (E c').property).2, ?_⟩
    · intro eq
      exact hne (congrArg Subtype.val (E.injective (Subtype.ext eq)))
    · exact (toyNativeWindowCrossEquiv_lowerComponent data wf A _ _ hUA hDA b c').mp same
  · intro member
    obtain ⟨_, _, e, he, hne, _, same⟩ := Finset.mem_filter.mp member
    let c := E.symm ⟨e, he⟩
    have cDecode : E c = ⟨e, he⟩ := E.apply_symm_apply _
    refine Finset.mem_filter.mpr ⟨b.property,
      (((native data wf A).incidence.mem_toyCrossBonds _ _ _ _).mp b.property).2,
      c.val, c.property, ?_,
      (((native data wf A).incidence.mem_toyCrossBonds _ _ _ _).mp c.property).2, ?_⟩
    · intro eq
      apply hne
      have eq' := congrArg (fun z => (E z).val) (Subtype.ext eq : c = b)
      rw [cDecode] at eq'
      exact eq'
    · apply (toyNativeWindowCrossEquiv_lowerComponent data wf A _ _ hUA hDA b c).mpr
      change data.incidence.SameBondComponentWithin _
        ⟨wf.bondOrientation.childAtom (E b).val, _⟩
        ⟨wf.bondOrientation.childAtom (E c).val, _⟩
      simpa only [cDecode] using same

/-- The full literal paired-cross-bond carrier survives the native free cut
bijectively. Both directions use the original edge-copy map and induced
lower connectivity, without a tree or upper-incidence assumption. -/
def toyNativeWindowPairedCrossEquiv (lower upper : AtomLayer data.layers.bounds)
    (hUA : data.layers.toyUpperAtoms lower upper ⊆ A) (hDA : data.layers.atomsAt lower ⊆ A) :
    ↥(toyNativeWindowPairedCrossBonds data wf A lower upper) ≃
      ↥(data.layers.toyPairedCrossBonds wf.bondOrientation lower upper) :=
  Equiv.ofBijective (fun b =>
    let cross := ⟨b.val, (Finset.mem_filter.mp b.property).1⟩
    ⟨(toyNativeWindowCrossEquiv data wf A _ _ hUA hDA cross).val,
      (paired_iff data wf A lower upper hUA hDA cross).mp b.property⟩) (by
    constructor
    · intro b c same
      apply Subtype.ext
      exact (originalBondEmbedding data wf A).injective (congrArg Subtype.val same)
    · intro e
      let E := toyNativeWindowCrossEquiv data wf A _ _ hUA hDA
      let original : ↥(data.incidence.toyCrossBonds wf.bondOrientation
          (data.layers.toyUpperAtoms lower upper) (data.layers.atomsAt lower)) :=
        ⟨e.val, (Finset.mem_filter.mp e.property).1⟩
      let b := E.symm original
      have decode : E b = original := E.apply_symm_apply _
      have mem : b.val ∈ toyNativeWindowPairedCrossBonds data wf A lower upper := by
        apply (paired_iff data wf A lower upper hUA hDA b).mpr
        change (E b).val ∈ _
        rw [decode]
        exact e.property
      refine ⟨⟨b.val, mem⟩, Subtype.ext ?_⟩
      change (E b).val = e.val
      exact congrArg Subtype.val decode)

/-- Exact cardinality, derived only after the literal paired-bond bijection.
It transports any already-proved lower bound, leaving its original rho unchanged. -/
theorem toyNativeWindowPairedCrossBonds_card (lower upper : AtomLayer data.layers.bounds)
    (hUA : data.layers.toyUpperAtoms lower upper ⊆ A) (hDA : data.layers.atomsAt lower ⊆ A) :
    (toyNativeWindowPairedCrossBonds data wf A lower upper).card =
      (data.layers.toyPairedCrossBonds wf.bondOrientation lower upper).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (toyNativeWindowPairedCrossEquiv data wf A lower upper hUA hDA)


/-- The paired-bond bijection reads the literal original edge, not just its endpoints. -/
theorem toyNativeWindowPairedCrossEquiv_originalEdge
    (lower upper : AtomLayer data.layers.bounds)
    (hUA : data.layers.toyUpperAtoms lower upper ⊆ A) (hDA : data.layers.atomsAt lower ⊆ A)
    (b : ↥(toyNativeWindowPairedCrossBonds data wf A lower upper)) :
    data.toyCutOutputEdgeOriginal wf A true b.val.val =
      (toyNativeWindowPairedCrossEquiv data wf A lower upper hUA hDA b).val.val := rfl

/-- The paired native bond and both native endpoint clocks read the same
original edge phase and endpoint clocks on every original associated state. -/
theorem toyNativeWindowPairedCrossEquiv_reader
    (lower upper : AtomLayer data.layers.bounds)
    (hUA : data.layers.toyUpperAtoms lower upper ⊆ A) (hDA : data.layers.atomsAt lower ⊆ A)
    (b : ↥(toyNativeWindowPairedCrossBonds data wf A lower upper))
    (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let e := (toyNativeWindowPairedCrossEquiv data wf A lower upper hUA hDA b).val
    let output := data.toyCutOutputReader wf A true d z
    output.1 b.val.val = z.1 e.val ∧
    output.2 ((nativeOrientation data wf A).parentAtom b.val) =
      z.2 (wf.bondOrientation.parentAtom e) ∧
    output.2 ((nativeOrientation data wf A).childAtom b.val) =
      z.2 (wf.bondOrientation.childAtom e) := by
  exact ⟨rfl, congrArg z.2 (bond_parent_decode data wf A b.val),
    congrArg z.2 (bond_child_decode data wf A b.val)⟩

/-- Specialization to the actual selected closed window requires only the
original ordering of the two layers; its two region inclusions are proved. -/
theorem toySelectedNativeWindowPairedCrossBonds_card
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val) :
    (toyNativeWindowPairedCrossBonds data wf
      (data.layers.toySelectedAtoms lower upper) lower upper).card =
      (data.layers.toyPairedCrossBonds wf.bondOrientation lower upper).card := by
  apply toyNativeWindowPairedCrossBonds_card
  · rw [data.layers.toySelectedAtoms_eq_upper_union_lower lower upper horder]
    exact Finset.subset_union_left
  · rw [data.layers.toySelectedAtoms_eq_upper_union_lower lower upper horder]
    exact Finset.subset_union_right

end
end Boltzmann.Molecule.MoleculeData
