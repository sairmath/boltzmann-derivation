module

public import Boltzmann.Molecule.ExactDefinition320
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Molecule.ODeletionCSkeleton
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Equation (3.7): the whole-layer recollision cap bounds every cluster

Locked source: arXiv:2408.07818v3, Definition 3.13, printed page 28;
Definition 3.20(4) and equation (3.7), printed page 32.

Equation (3.7) caps the recollision number `ρ(M_ℓ)` of the whole top layer
of an `F^{trc.err}` molecule, on a layer that is connected and has only
C-atoms.  The corrected finiteness result for that family reads the cap per
cluster.  This file proves that reading from the literal one.

On a layer with only C-atoms every maximal ov-segment inside the layer is a
single edge, so the layer's deleted C-skeleton bonds are its literal bonds.
Connectedness puts every C-atom of the layer in one cluster.  That cluster's
bond multigraph is therefore isomorphic to the bond multigraph induced on the
layer's atoms, whose circuit rank is `ρ(M_ℓ)`; every other cluster has no
C-atom and recollision number zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

namespace RawIncidence

/-! ## Endpoint atoms of a bond -/

/-- An atom carrying a bond on its top side is the bond's child. -/
theorem BondOrientationWellFormed.eq_childAtom_of_edgeAtAtomOnSide_top
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge) {atom : M.Atom}
    (hatom : M.EdgeAtAtomOnSide atom .top bond.1) :
    atom = h.childAtom bond :=
  h.eq_childAtom_of_parentVia
    ⟨bond.2, (h.parentVia_endpoints bond).2.1, hatom⟩

/-- An atom carrying a bond on its bottom side is the bond's parent. -/
theorem BondOrientationWellFormed.eq_parentAtom_of_edgeAtAtomOnSide_bottom
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge) {atom : M.Atom}
    (hatom : M.EdgeAtAtomOnSide atom .bottom bond.1) :
    atom = h.parentAtom bond :=
  h.eq_parentAtom_of_parentVia
    ⟨bond.2, hatom, (h.parentVia_endpoints bond).2.2⟩

/-- An O-serial step out of a bond passes through one of its two endpoint
atoms. -/
theorem BondOrientationWellFormed.oSerialAdjacent_bond_endpoint
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge) {other : M.Edge}
    (hstep : M.OSerialAdjacent bond.1 other) :
    ∃ atom : M.Atom, M.atomKind atom = .O ∧
      (atom = h.parentAtom bond ∨ atom = h.childAtom bond) := by
  rcases hstep with ⟨atom, hO, hserial⟩ | ⟨atom, hO, hserial⟩
  · exact ⟨atom, hO, Or.inl
      (h.eq_parentAtom_of_edgeAtAtomOnSide_bottom bond hserial.1)⟩
  · exact ⟨atom, hO, Or.inr
      (h.eq_childAtom_of_edgeAtAtomOnSide_top bond hserial.2.1)⟩

/-- A bond whose two endpoint atoms are C-atoms is alone in its maximal
ov-segment. -/
theorem BondOrientationWellFormed.sameMaximalOvSegment_iff_eq_of_endpoints_C
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge)
    (hparent : M.atomKind (h.parentAtom bond) = .C)
    (hchild : M.atomKind (h.childAtom bond) = .C)
    (other : M.Edge) :
    M.SameMaximalOvSegment bond.1 other ↔ bond.1 = other := by
  constructor
  · intro hsame
    induction hsame with
    | refl => rfl
    | @tail middle last _ hstep ih =>
        subst ih
        obtain ⟨atom, hO, hatom⟩ :=
          h.oSerialAdjacent_bond_endpoint bond hstep
        rcases hatom with rfl | rfl
        · rw [hparent] at hO; cases hO
        · rw [hchild] at hO; cases hO
  · rintro rfl
    exact M.sameMaximalOvSegment_refl bond.1

/-- The maximal ov-segment edge class of such a bond is the singleton. -/
theorem BondOrientationWellFormed.maximalOvSegmentEdges_eq_singleton_of_endpoints_C
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge)
    (hparent : M.atomKind (h.parentAtom bond) = .C)
    (hchild : M.atomKind (h.childAtom bond) = .C) :
    M.maximalOvSegmentEdges bond.1 = {bond.1} := by
  ext current
  rw [M.mem_maximalOvSegmentEdges, Finset.mem_singleton,
    h.sameMaximalOvSegment_iff_eq_of_endpoints_C bond hparent hchild]
  exact eq_comm

/-- An edge with a port on each side is a bond. -/
theorem LinePathWellFormed.edgeForm_eq_bond_of_ports_both_sides
    {M : RawIncidence} (h : M.LinePathWellFormed) (edge : M.Edge)
    {bottomPort topPort : M.Port}
    (hbottom : bottomPort ∈ M.portsOfEdgeOnSide edge .bottom)
    (htop : topPort ∈ M.portsOfEdgeOnSide edge .top) :
    M.edgeForm edge = .bond := by
  have hne : bottomPort ≠ topPort := by
    intro heq
    have h1 := ((M.mem_portsOfEdgeOnSide edge .bottom bottomPort).mp hbottom).2
    have h2 := ((M.mem_portsOfEdgeOnSide edge .top topPort).mp htop).2
    rw [heq] at h1
    rw [h1] at h2
    cases h2
  have hcard : 2 ≤ (M.portsOfEdge edge).card := by
    have hsub : ({bottomPort, topPort} : Finset M.Port) ⊆ M.portsOfEdge edge := by
      intro port hport
      rw [Finset.mem_insert, Finset.mem_singleton] at hport
      rw [M.mem_portsOfEdge]
      rcases hport with rfl | rfl
      · exact ((M.mem_portsOfEdgeOnSide edge .bottom port).mp hbottom).1
      · exact ((M.mem_portsOfEdgeOnSide edge .top port).mp htop).1
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  cases hform : M.edgeForm edge with
  | bond => rfl
  | nonemptyEnd status =>
      have := h.nonemptyEndArity edge status hform
      omega
  | emptyEnd =>
      have := h.emptyEndArity edge hform
      omega

end RawIncidence

/-! ## Two list facts -/

private theorem list_eq_singleton_of_nodup_toFinset_eq {α : Type*} [DecidableEq α]
    {l : List α} {a : α} (hnd : l.Nodup) (hne : l ≠ [])
    (hfin : l.toFinset = {a}) : l = [a] := by
  have hall : ∀ x ∈ l, x = a := by
    intro x hx
    have : x ∈ l.toFinset := List.mem_toFinset.mpr hx
    rw [hfin, Finset.mem_singleton] at this
    exact this
  cases l with
  | nil => exact absurd rfl hne
  | cons x t =>
      have hx : x = a := hall x (List.mem_cons_self ..)
      have ht : t = [] := by
        by_contra hcontra
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil t hcontra
        have hya : y = a := hall y (List.mem_cons_of_mem x hy)
        have hnot := (List.nodup_cons.mp hnd).1
        rw [hx] at hnot
        rw [hya] at hy
        exact hnot hy
      rw [hx, ht]

private theorem list_eq_singleton_of_nodup_head_eq_getLast {α : Type*}
    {l : List α} (hnd : l.Nodup) (hne : l ≠ [])
    (heq : l.head hne = l.getLast hne) : l = [l.head hne] := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x t =>
      cases t with
      | nil => rfl
      | cons y u =>
          exfalso
          have hmem : (y :: u).getLast (List.cons_ne_nil y u) ∈ y :: u :=
            List.getLast_mem _
          have hlast : (x :: y :: u).getLast hne =
              (y :: u).getLast (List.cons_ne_nil y u) :=
            List.getLast_cons (List.cons_ne_nil y u)
          rw [hlast] at heq
          have hhead : (x :: y :: u).head hne = x := rfl
          rw [hhead] at heq
          rw [← heq] at hmem
          exact (List.nodup_cons.mp hnd).1 hmem

/-- An equivalence generated by an empty relation is equality. -/
private theorem eqvGen_eq_of_empty {α : Type*} {r : α → α → Prop}
    (hempty : ∀ x y, ¬ r x y) {a b : α} (hgen : Relation.EqvGen r a b) :
    a = b := by
  induction hgen with
  | rel x y hxy => exact absurd hxy (hempty x y)
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

namespace MoleculeData

variable (data : MoleculeData) (h : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)

/-- The bonds of the molecule with both endpoint atoms in one layer. -/
abbrev LayerBondIn :=
  data.incidence.BondIn h.bondOrientation (data.layers.atomsAt layer)

/-! ## A C-only layer: skeleton bonds are literal bonds -/

section COnly

variable (hC : data.incidence.IsCAtomSet (data.layers.atomsAt layer))
include hC

theorem layerBondIn_parentAtom_kind (bond : data.LayerBondIn h layer) :
    data.incidence.atomKind (h.bondOrientation.parentAtom bond.1) = .C :=
  hC _ ((data.incidence.mem_bondsWithin _ _ bond.1).mp bond.2).1

theorem layerBondIn_childAtom_kind (bond : data.LayerBondIn h layer) :
    data.incidence.atomKind (h.bondOrientation.childAtom bond.1) = .C :=
  hC _ ((data.incidence.mem_bondsWithin _ _ bond.1).mp bond.2).2

/-- The oriented maximal ov-segment of a layer bond is the bond alone. -/
theorem layerBondIn_orientedCSkeletonEdge_edges (bond : data.LayerBondIn h layer) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf bond.1.1)).edges = [bond.1.1] := by
  classical
  apply list_eq_singleton_of_nodup_toFinset_eq
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf bond.1.1)).nodup
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf bond.1.1)).nonempty
  rw [RawIncidence.orientedCSkeletonEdge,
    RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv_symm_toFinset]
  exact h.bondOrientation.maximalOvSegmentEdges_eq_singleton_of_endpoints_C bond.1
    (data.layerBondIn_parentAtom_kind h layer hC bond)
    (data.layerBondIn_childAtom_kind h layer hC bond)

theorem layerBondIn_orientedCSkeletonEdge_firstEdge (bond : data.LayerBondIn h layer) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf bond.1.1)).firstEdge = bond.1.1 := by
  unfold RawIncidence.OvSegment.firstEdge
  have hedges := data.layerBondIn_orientedCSkeletonEdge_edges h layer hC bond
  revert hedges
  generalize (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf bond.1.1)) = segment
  intro hedges
  revert hedges
  generalize segment.nonempty = hne
  intro hedges
  revert hne
  rw [hedges]
  intro _
  rfl

theorem layerBondIn_orientedCSkeletonEdge_lastEdge (bond : data.LayerBondIn h layer) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf bond.1.1)).lastEdge = bond.1.1 := by
  unfold RawIncidence.OvSegment.lastEdge
  have hedges := data.layerBondIn_orientedCSkeletonEdge_edges h layer hC bond
  revert hedges
  generalize (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf bond.1.1)) = segment
  intro hedges
  revert hedges
  generalize segment.nonempty = hne
  intro hedges
  revert hne
  rw [hedges]
  intro _
  rfl

/-- The child C-atom of a layer bond. -/
def layerBondInChildCAtom (bond : data.LayerBondIn h layer) : data.incidence.CAtom :=
  ⟨h.bondOrientation.childAtom bond.1, data.layerBondIn_childAtom_kind h layer hC bond⟩

/-- The parent C-atom of a layer bond. -/
def layerBondInParentCAtom (bond : data.LayerBondIn h layer) : data.incidence.CAtom :=
  ⟨h.bondOrientation.parentAtom bond.1, data.layerBondIn_parentAtom_kind h layer hC bond⟩

theorem layerBondInChildCAtom_mem (bond : data.LayerBondIn h layer) :
    data.layerBondInChildCAtom h layer hC bond ∈
      data.incidence.cAtomsAtEdgeSide bond.1.1 .top := by
  rw [RawIncidence.mem_cAtomsAtEdgeSide]
  exact (h.bondOrientation.parentVia_endpoints bond.1).2.2

theorem layerBondInParentCAtom_mem (bond : data.LayerBondIn h layer) :
    data.layerBondInParentCAtom h layer hC bond ∈
      data.incidence.cAtomsAtEdgeSide bond.1.1 .bottom := by
  rw [RawIncidence.mem_cAtomsAtEdgeSide]
  exact (h.bondOrientation.parentVia_endpoints bond.1).2.1

theorem cAtomsAtEdgeSide_top_card_of_layerBondIn (bond : data.LayerBondIn h layer) :
    (data.incidence.cAtomsAtEdgeSide bond.1.1 .top).card = 1 := by
  have hle := data.incidence.card_cAtomsAtEdgeSide_le_one h.linePathWellFormed bond.1.1 .top
  have hpos := Finset.card_pos.mpr ⟨_, data.layerBondInChildCAtom_mem h layer hC bond⟩
  omega

theorem cAtomsAtEdgeSide_bottom_card_of_layerBondIn (bond : data.LayerBondIn h layer) :
    (data.incidence.cAtomsAtEdgeSide bond.1.1 .bottom).card = 1 := by
  have hle := data.incidence.card_cAtomsAtEdgeSide_le_one h.linePathWellFormed bond.1.1 .bottom
  have hpos := Finset.card_pos.mpr ⟨_, data.layerBondInParentCAtom_mem h layer hC bond⟩
  omega

/-- The maximal ov-segment of a layer bond is a skeleton bond. -/
theorem layerBondIn_cSkeletonEdgeForm (bond : data.LayerBondIn h layer) :
    data.incidence.cSkeletonEdgeForm h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf bond.1.1) = .bond := by
  rw [data.incidence.cSkeletonEdgeForm_eq_bond_iff]
  unfold RawIncidence.cSkeletonEndpointSlotNumber
  dsimp only
  rw [data.layerBondIn_orientedCSkeletonEdge_firstEdge h layer hC bond,
    data.layerBondIn_orientedCSkeletonEdge_lastEdge h layer hC bond,
    data.cAtomsAtEdgeSide_top_card_of_layerBondIn h layer hC bond,
    data.cAtomsAtEdgeSide_bottom_card_of_layerBondIn h layer hC bond]

/-- The maximal ov-segment of a layer bond lies in the layer. -/
theorem layerBondIn_isLayerCSkeletonEdge (bond : data.LayerBondIn h layer) :
    data.IsLayerCSkeletonEdge h layer (data.incidence.maximalOvSegmentOf bond.1.1) := by
  refine ⟨?_, ?_⟩
  · intro atom hatom
    unfold RawIncidence.cSkeletonEndpoints at hatom
    dsimp only at hatom
    rw [data.layerBondIn_orientedCSkeletonEdge_firstEdge h layer hC bond,
      data.layerBondIn_orientedCSkeletonEdge_lastEdge h layer hC bond,
      Finset.mem_union, RawIncidence.mem_cAtomsAtEdgeSide,
      RawIncidence.mem_cAtomsAtEdgeSide] at hatom
    rcases hatom with hatom | hatom
    · rw [h.bondOrientation.eq_childAtom_of_edgeAtAtomOnSide_top bond.1 hatom]
      exact (data.layers.mem_atomsAt layer _).mp
        ((data.incidence.mem_bondsWithin _ _ bond.1).mp bond.2).2
    · rw [h.bondOrientation.eq_parentAtom_of_edgeAtAtomOnSide_bottom bond.1 hatom]
      exact (data.layers.mem_atomsAt layer _).mp
        ((data.incidence.mem_bondsWithin _ _ bond.1).mp bond.2).1
  · rw [data.layerBondIn_orientedCSkeletonEdge_firstEdge h layer hC bond,
      data.layerBondIn_orientedCSkeletonEdge_lastEdge h layer hC bond]
    exact Relation.EqvGen.refl _

/-- A layer bond as a layer C-skeleton bond. -/
def layerBondInToSkeleton (bond : data.LayerBondIn h layer) :
    data.LayerCSkeletonBond h layer :=
  ⟨⟨data.incidence.maximalOvSegmentOf bond.1.1,
      data.layerBondIn_cSkeletonEdgeForm h layer hC bond⟩,
    data.layerBondIn_isLayerCSkeletonEdge h layer hC bond⟩

/-! ## From a layer skeleton bond back to the bond -/

/-- On a C-only layer, a layer skeleton bond's oriented segment begins and
ends at the same edge. -/
theorem layerCSkeletonBond_firstEdge_eq_lastEdge (bond : data.LayerCSkeletonBond h layer) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge =
      (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).lastEdge := by
  apply eqvGen_eq_of_empty _ bond.2.2
  intro x y hxy
  obtain ⟨atom, hlayer, hO, _⟩ := hxy
  have hCatom := hC atom ((data.layers.mem_atomsAt layer atom).mpr hlayer)
  rw [hCatom] at hO
  cases hO

theorem layerCSkeletonBond_edges (bond : data.LayerCSkeletonBond h layer) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).edges =
      [(data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge] :=
  list_eq_singleton_of_nodup_head_eq_getLast
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).nodup
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).nonempty
    (data.layerCSkeletonBond_firstEdge_eq_lastEdge h layer hC bond)

omit hC in
/-- The lower endpoint sits on the top side of the first edge. -/
theorem layerCSkeletonBondLowerEndpoint_edgeAtAtomOnSide
    (bond : data.LayerCSkeletonBond h layer) :
    data.incidence.EdgeAtAtomOnSide
      (data.layerCSkeletonBondLowerEndpoint h layer bond).1.1 .top
      (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge :=
  (RawIncidence.mem_cAtomsAtEdgeSide _ _ _ _).mp
    (data.layerCSkeletonBondLowerCAtom_mem h layer bond)

/-- The upper endpoint sits on the bottom side of the first edge. -/
theorem layerCSkeletonBondUpperEndpoint_edgeAtAtomOnSide
    (bond : data.LayerCSkeletonBond h layer) :
    data.incidence.EdgeAtAtomOnSide
      (data.layerCSkeletonBondUpperEndpoint h layer bond).1.1 .bottom
      (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge := by
  rw [data.layerCSkeletonBond_firstEdge_eq_lastEdge h layer hC bond]
  exact (RawIncidence.mem_cAtomsAtEdgeSide _ _ _ _).mp
    (data.layerCSkeletonBondUpperCAtom_mem h layer bond)

/-- The first edge of a layer skeleton bond is a literal bond. -/
theorem layerCSkeletonBond_firstEdge_form (bond : data.LayerCSkeletonBond h layer) :
    data.incidence.edgeForm
      (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge =
        .bond := by
  obtain ⟨topPort, htopMem, htopEdge⟩ :=
    data.layerCSkeletonBondLowerEndpoint_edgeAtAtomOnSide h layer bond
  obtain ⟨bottomPort, hbottomMem, hbottomEdge⟩ :=
    data.layerCSkeletonBondUpperEndpoint_edgeAtAtomOnSide h layer hC bond
  refine h.linePathWellFormed.edgeForm_eq_bond_of_ports_both_sides _
    (bottomPort := bottomPort) (topPort := topPort) ?_ ?_
  · rw [RawIncidence.mem_portsOfEdgeOnSide]
    exact ⟨hbottomEdge, ((RawIncidence.mem_portsAtAtomOnSide _ _ _ _).mp hbottomMem).2⟩
  · rw [RawIncidence.mem_portsOfEdgeOnSide]
    exact ⟨htopEdge, ((RawIncidence.mem_portsAtAtomOnSide _ _ _ _).mp htopMem).2⟩

/-- The literal bond of a layer skeleton bond. -/
def layerCSkeletonBondEdge (bond : data.LayerCSkeletonBond h layer) :
    data.incidence.BondEdge :=
  ⟨(data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge,
    data.layerCSkeletonBond_firstEdge_form h layer hC bond⟩

theorem layerCSkeletonBondLowerEndpoint_eq_childAtom (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCSkeletonBondLowerEndpoint h layer bond).1.1 =
      h.bondOrientation.childAtom (data.layerCSkeletonBondEdge h layer hC bond) :=
  h.bondOrientation.eq_childAtom_of_edgeAtAtomOnSide_top _
    (data.layerCSkeletonBondLowerEndpoint_edgeAtAtomOnSide h layer bond)

theorem layerCSkeletonBondUpperEndpoint_eq_parentAtom (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCSkeletonBondUpperEndpoint h layer bond).1.1 =
      h.bondOrientation.parentAtom (data.layerCSkeletonBondEdge h layer hC bond) :=
  h.bondOrientation.eq_parentAtom_of_edgeAtAtomOnSide_bottom _
    (data.layerCSkeletonBondUpperEndpoint_edgeAtAtomOnSide h layer hC bond)

/-- A layer skeleton bond as a layer bond. -/
def layerCSkeletonBondToLayerBondIn (bond : data.LayerCSkeletonBond h layer) :
    data.LayerBondIn h layer :=
  ⟨data.layerCSkeletonBondEdge h layer hC bond, by
    rw [RawIncidence.mem_bondsWithin]
    refine ⟨?_, ?_⟩
    · rw [← data.layerCSkeletonBondUpperEndpoint_eq_parentAtom h layer hC bond]
      exact (data.layers.mem_atomsAt layer _).mpr
        (data.layerCSkeletonBondUpperEndpoint h layer bond).2
    · rw [← data.layerCSkeletonBondLowerEndpoint_eq_childAtom h layer hC bond]
      exact (data.layers.mem_atomsAt layer _).mpr
        (data.layerCSkeletonBondLowerEndpoint h layer bond).2⟩

theorem layerBondInToSkeleton_toLayerBondIn (bond : data.LayerBondIn h layer) :
    data.layerCSkeletonBondToLayerBondIn h layer hC
      (data.layerBondInToSkeleton h layer hC bond) = bond := by
  apply Subtype.ext
  apply Subtype.ext
  exact data.layerBondIn_orientedCSkeletonEdge_firstEdge h layer hC bond

theorem layerCSkeletonBondToLayerBondIn_toSkeleton (bond : data.LayerCSkeletonBond h layer) :
    data.layerBondInToSkeleton h layer hC
      (data.layerCSkeletonBondToLayerBondIn h layer hC bond) = bond := by
  apply Subtype.ext
  apply Subtype.ext
  symm
  apply RawIncidence.eq_maximalOvSegmentOf_of_mem data.incidence bond.1.1
  rw [← RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv_symm_toFinset
    h.linePathWellFormed bond.1.1, List.mem_toFinset]
  exact List.head_mem _

/-- On a C-only layer, layer skeleton bonds are the layer's literal bonds. -/
def layerBondInEquivSkeleton : data.LayerBondIn h layer ≃ data.LayerCSkeletonBond h layer where
  toFun := data.layerBondInToSkeleton h layer hC
  invFun := data.layerCSkeletonBondToLayerBondIn h layer hC
  left_inv := data.layerBondInToSkeleton_toLayerBondIn h layer hC
  right_inv := data.layerCSkeletonBondToLayerBondIn_toSkeleton h layer hC

/-- On a C-only layer, layer C-atoms are the layer's atoms. -/
def layerCAtomEquivAtomIn :
    data.LayerCAtom layer ≃ data.incidence.AtomIn (data.layers.atomsAt layer) where
  toFun atom := ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩
  invFun atom := ⟨⟨atom.1, hC atom.1 atom.2⟩, (data.layers.mem_atomsAt layer _).mp atom.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

end COnly

/-! ## Connectedness puts every layer C-atom in one cluster -/

section Connected

variable (hC : data.incidence.IsCAtomSet (data.layers.atomsAt layer))
include hC

/-- An atom of a C-only layer as a layer C-atom. -/
def layerCAtomOfAtomIn (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    data.LayerCAtom layer :=
  (data.layerCAtomEquivAtomIn layer hC).symm atom

omit hC in
/-- Two layer C-atoms on a common line belong to the same exact cluster. -/
theorem exactLayerClusterOfCAtom_eq_of_atomOnLine (first second : data.LayerCAtom layer)
    (line : data.incidence.Line)
    (hfirst : data.incidence.AtomOnLine first.1.1 line)
    (hsecond : data.incidence.AtomOnLine second.1.1 line) :
    data.exactLayerClusterOfCAtom h layer first =
      data.exactLayerClusterOfCAtom h layer second := by
  rw [← data.exactLayerClusterOfLine_eq_clusterOfCAtom h layer first line hfirst,
    ← data.exactLayerClusterOfLine_eq_clusterOfCAtom h layer second line hsecond]
  congr 1

/-- Bond-adjacent layer atoms belong to the same exact cluster. -/
theorem exactLayerClusterOfCAtom_eq_of_bondAdjacent
    (first second : data.incidence.AtomIn (data.layers.atomsAt layer))
    (hadj : data.incidence.BondAdjacent first.1 second.1) :
    data.exactLayerClusterOfCAtom h layer (data.layerCAtomOfAtomIn layer hC first) =
      data.exactLayerClusterOfCAtom h layer (data.layerCAtomOfAtomIn layer hC second) := by
  rcases hadj with ⟨edge, _, hbottom, htop⟩ | ⟨edge, _, hbottom, htop⟩
  · exact data.exactLayerClusterOfCAtom_eq_of_atomOnLine h layer _ _
      (data.incidence.lineOfEdge edge)
      (data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hbottom)
      (data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide htop)
  · exact data.exactLayerClusterOfCAtom_eq_of_atomOnLine h layer _ _
      (data.incidence.lineOfEdge edge)
      (data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide htop)
      (data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hbottom)

/-- Bond-connected layer atoms belong to the same exact cluster. -/
theorem exactLayerClusterOfCAtom_eq_of_sameBondComponent
    (first second : data.incidence.AtomIn (data.layers.atomsAt layer))
    (hsame : data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) first second) :
    data.exactLayerClusterOfCAtom h layer (data.layerCAtomOfAtomIn layer hC first) =
      data.exactLayerClusterOfCAtom h layer (data.layerCAtomOfAtomIn layer hC second) := by
  induction hsame with
  | rel x y hxy => exact data.exactLayerClusterOfCAtom_eq_of_bondAdjacent h layer hC x y hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On a connected C-only layer every layer C-atom lies in one cluster. -/
theorem exactLayerClusterOfCAtom_eq_of_connected
    (hconn : data.incidence.bondComponentNumber (data.layers.atomsAt layer) ≤ 1)
    (first second : data.LayerCAtom layer) :
    data.exactLayerClusterOfCAtom h layer first =
      data.exactLayerClusterOfCAtom h layer second := by
  have hconn' : Fintype.card (data.incidence.BondComponent (data.layers.atomsAt layer)) ≤ 1 := by
    unfold RawIncidence.bondComponentNumber at hconn
    convert hconn
  haveI : Subsingleton (data.incidence.BondComponent (data.layers.atomsAt layer)) :=
    Fintype.card_le_one_iff_subsingleton.mp hconn'
  let x := data.layerCAtomEquivAtomIn layer hC first
  let y := data.layerCAtomEquivAtomIn layer hC second
  have hsame : data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) x y :=
    Quotient.exact (Subsingleton.elim
      (Quotient.mk (data.incidence.bondComponentSetoid (data.layers.atomsAt layer)) x)
      (Quotient.mk (data.incidence.bondComponentSetoid (data.layers.atomsAt layer)) y))
  have key := data.exactLayerClusterOfCAtom_eq_of_sameBondComponent h layer hC x y hsame
  simpa [layerCAtomOfAtomIn, x, y] using key

/-! ## The cluster multigraph of a connected C-only layer -/

/-- The bond multigraph of the cluster carrying every layer C-atom is the
bond multigraph induced on the layer's atoms. -/
def exactLayerClusterBondMultigraphIsoInduced (cluster : data.ExactLayerCluster layer)
    (hall : ∀ atom : data.LayerCAtom layer,
      data.exactLayerClusterOfCAtom h layer atom = cluster) :
    FiniteUndirectedMultigraphIso
      (data.exactLayerClusterBondMultigraph h layer cluster)
      (data.incidence.inducedBondMultigraph h.bondOrientation (data.layers.atomsAt layer)) where
  vertexEquiv := (Equiv.subtypeUnivEquiv hall).trans (data.layerCAtomEquivAtomIn layer hC)
  edgeEquiv := (Equiv.subtypeUnivEquiv (fun bond => hall _)).trans
    (data.layerBondInEquivSkeleton h layer hC).symm
  endpoints_map edge := by
    show Sym2.mk _ _ = Sym2.map _ (Sym2.mk _ _)
    rw [Sym2.map_mk]
    apply Sym2.eq_iff.mpr
    right
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · exact (data.layerCSkeletonBondUpperEndpoint_eq_parentAtom h layer hC edge.1).symm
    · exact (data.layerCSkeletonBondLowerEndpoint_eq_childAtom h layer hC edge.1).symm

/-- **The whole-layer recollision number bounds every cluster** on a
connected C-only layer. -/
theorem exactLayerClusterRecollisionNumber_le_recollisionNumber
    (hconn : data.incidence.bondComponentNumber (data.layers.atomsAt layer) ≤ 1)
    (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterRecollisionNumber h layer cluster ≤
      data.incidence.recollisionNumber h.bondOrientation (data.layers.atomsAt layer) := by
  by_cases hex : ∃ atom : data.LayerCAtom layer,
      data.exactLayerClusterOfCAtom h layer atom = cluster
  · obtain ⟨atom₀, hatom₀⟩ := hex
    have hall : ∀ atom : data.LayerCAtom layer,
        data.exactLayerClusterOfCAtom h layer atom = cluster :=
      fun atom =>
        (data.exactLayerClusterOfCAtom_eq_of_connected h layer hC hconn atom atom₀).trans hatom₀
    rw [← data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
    exact le_of_eq
      (data.exactLayerClusterBondMultigraphIsoInduced h layer hC cluster hall).circuitRank_eq
  · have hex' : ∀ atom : data.LayerCAtom layer,
        data.exactLayerClusterOfCAtom h layer atom ≠ cluster :=
      fun atom hatom => hex ⟨atom, hatom⟩
    have hzero : data.exactLayerClusterRecollisionNumber h layer cluster = 0 := by
      let graph := data.exactLayerClusterBondMultigraph h layer cluster
      letI : IsEmpty (data.ExactLayerClusterCAtom h layer cluster) :=
        ⟨fun atom => hex' atom.1 atom.2⟩
      letI : IsEmpty (data.ExactLayerClusterBond h layer cluster) :=
        ⟨fun bond => hex' _ bond.2⟩
      letI : IsEmpty graph.Component :=
        ⟨fun component => Quotient.inductionOn component
          (fun vertex => isEmptyElim vertex)⟩
      change graph.circuitRank = 0
      simp [FiniteUndirectedMultigraph.circuitRank]
    rw [hzero]
    exact data.incidence.recollisionNumber_nonneg _ _

end Connected

/-- **The recollision half of the per-cluster reading of (3.7).**  The literal
whole-layer bound `ρ(M_ℓ) ≤ 2Γ`, on a layer that is connected and has only
C-atoms, bounds every top cluster. -/
theorem definition320TruncationTopClause_clusterRecollisionNumber_le
    (parameters : Definition320Parameters)
    (hclause : Definition320TruncationTopClause parameters data h)
    (cluster : data.ExactLayerCluster data.layers.bounds.top) :
    data.exactLayerClusterRecollisionNumber h data.layers.bounds.top cluster ≤
      (2 * parameters.recollisionCap : ℕ) :=
  (data.exactLayerClusterRecollisionNumber_le_recollisionNumber h _
    hclause.2.1 hclause.1.1 cluster).trans hclause.2.2.2.1

end MoleculeData

end

end Boltzmann.Molecule
