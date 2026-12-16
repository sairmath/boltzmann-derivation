module

public import Boltzmann.Estimates.Section15QuantitativeTreeTopCore
public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.LayerCutEdgeForms
public import Boltzmann.Molecule.Section15RootPadding

/-!
# Section 15 trees: incidence matches with the top molecule `N₂`

Source: arXiv:2408.07818v3, printed page 178 ("first cut `Mℓ` as free, then
cut it using Proposition 15.1"), the construction between (5.96) and (5.97)
(printed pages 59--60: the selected collision component placed in one layer
with genuine empty root spectators), the temporal layer cut before (5.88)
(printed pages 57--58) with Definition 8.1(3) (printed pages 67--68: induced
forms of an atom submolecule), and Definition 8.3 (printed pages 68--70).

The core match of `TopCoreProvenance` relates the actual E-word core with the
standalone top molecule `N₂` of a class.  This module produces such matches
from the data in which the top of a class is actually read:

* `TopEmbedding X data`: atoms and ports of `X` are the top-layer atoms and
  their ports, with the same kinds, sides and incidence; every edge of `X`
  carries a port; and the form of an edge is the free form when its original
  edge crosses the top layer, the original form otherwise.  Every such
  embedding gives an incidence match of `X` with `N₂(data)`
  (`TopEmbedding.toMatch`).
* `IncidenceEmbedding A B`: atoms and ports correspond bijectively and edges
  injectively, with kinds, forms, incidences and sides; it composes with
  isomorphisms (`transIso`).
* The temporal top-layer cut `data.layerCutMoleculeData … top` decodes its
  atoms and ports to the top-layer atoms and ports, and its retained forms
  are exactly the forms above (`LayerCutTop`), so an incidence embedding into
  it is a top embedding (`TopEmbedding.ofLayerCut`).
* The root padding of a molecule (the component plus atom-free spectator
  lines) contains the molecule as an incidence embedding
  (`section15RootPaddingEmbedding`): no atom or port is added.

Particle lines and initial links are not compared anywhere.

Nonclaims: no provenance, readback or class is constructed here, and nothing
about Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## Edges with ports -/

/-- Without empty ends, every edge carries a port. -/
theorem exists_port_of_noEmpty {M : RawIncidence} (path : M.LinePathWellFormed)
    (noEmpty : M.emptyEndEdges = ∅) (e : M.Edge) : ∃ p, M.portEdge p = e := by
  cases hform : M.edgeForm e with
  | bond =>
      have hcard := path.bondOrientation.bondsHaveTwoPorts e hform
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
      exact ⟨q, (M.mem_portsOfEdge e q).mp hq⟩
  | nonemptyEnd status =>
      have hcard := path.nonemptyEndArity e status hform
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
      exact ⟨q, (M.mem_portsOfEdge e q).mp hq⟩
  | emptyEnd =>
      have hmem : e ∈ M.emptyEndEdges := (mem_emptyEndEdges _ _).mpr hform
      rw [noEmpty] at hmem
      exact absurd hmem (Finset.notMem_empty _)

/-! ## Top embeddings -/

/-- **A top embedding** of `X` into a molecule: atoms and ports of `X` are the
top-layer atoms and their ports, with the same kinds, sides and incidence,
every edge of `X` carries a port, and the form of the edge of a port is the
free form when the original edge crosses the top layer, the original form
otherwise.  Lines and initial links are not compared. -/
structure TopEmbedding (X : RawIncidence) (data : MoleculeData) where
  atomEquiv : X.Atom ≃ {a : data.incidence.Atom // a ∈ TopMolecule.topAtoms data}
  portEquiv : X.Port ≃
    {p : data.incidence.Port // data.incidence.portAtom p ∈ TopMolecule.topAtoms data}
  portAtom_map : ∀ p, (atomEquiv (X.portAtom p)).1 = data.incidence.portAtom (portEquiv p).1
  portSide_map : ∀ p, X.portSide p = data.incidence.portSide (portEquiv p).1
  portEdge_eq_iff : ∀ p q, X.portEdge p = X.portEdge q ↔
    data.incidence.portEdge (portEquiv p).1 = data.incidence.portEdge (portEquiv q).1
  edge_has_port : ∀ e, ∃ p, X.portEdge p = e
  atomKind_map : ∀ a, data.incidence.atomKind (atomEquiv a).1 = X.atomKind a
  edgeForm_map : ∀ p, X.edgeForm (X.portEdge p) =
    if data.incidence.ToyCutCrosses (TopMolecule.topAtoms data)
        (data.incidence.portEdge (portEquiv p).1) then .nonemptyEnd .free
    else data.incidence.edgeForm (data.incidence.portEdge (portEquiv p).1)

namespace TopEmbedding

variable {X : RawIncidence} {data : MoleculeData} (E : TopEmbedding X data)
  (hdata : data.WellFormed)

/-- The port of `N₂` of a port of `X`. -/
def n2Port (p : X.Port) : (TopMolecule.topMolecule data hdata).incidence.Port :=
  (TopMolecule.portEquiv data hdata).symm (E.portEquiv p)

theorem portEquiv_n2Port (p : X.Port) :
    TopMolecule.portEquiv data hdata (E.n2Port hdata p) = E.portEquiv p :=
  Equiv.apply_symm_apply _ _

/-- The edge of `N₂` of an edge of `X`, read at one of its ports. -/
def edgeMap (e : X.Edge) : (TopMolecule.topMolecule data hdata).incidence.Edge :=
  (TopMolecule.topMolecule data hdata).incidence.portEdge
    (E.n2Port hdata (Classical.choose (E.edge_has_port e)))

/-- The edge of `N₂` is read at any port of the edge. -/
theorem edgeMap_portEdge (p : X.Port) :
    E.edgeMap hdata (X.portEdge p) =
      (TopMolecule.topMolecule data hdata).incidence.portEdge (E.n2Port hdata p) := by
  unfold edgeMap
  have hspec := Classical.choose_spec (E.edge_has_port (X.portEdge p))
  rw [TopMolecule.portEdge_eq_iff, portEquiv_n2Port, portEquiv_n2Port]
  exact (E.portEdge_eq_iff _ _).mp hspec

theorem edgeMap_injective : Function.Injective (E.edgeMap hdata) := by
  intro e e' h
  obtain ⟨p, rfl⟩ := E.edge_has_port e
  obtain ⟨p', rfl⟩ := E.edge_has_port e'
  rw [edgeMap_portEdge, edgeMap_portEdge, TopMolecule.portEdge_eq_iff, portEquiv_n2Port,
    portEquiv_n2Port] at h
  exact (E.portEdge_eq_iff p p').mpr h

theorem edgeMap_surjective : Function.Surjective (E.edgeMap hdata) := by
  intro f
  obtain ⟨q, rfl⟩ := TopMolecule.exists_port_of_edge data hdata f
  refine ⟨X.portEdge (E.portEquiv.symm (TopMolecule.portEquiv data hdata q)), ?_⟩
  rw [edgeMap_portEdge]
  congr 1
  unfold n2Port
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- **A top embedding is an incidence match with `N₂`.** -/
def toMatch : IncidenceMatch X (TopMolecule.topMolecule data hdata).incidence where
  atomEquiv := E.atomEquiv.trans (TopMolecule.atomEquiv data hdata).symm
  portEquiv := E.portEquiv.trans (TopMolecule.portEquiv data hdata).symm
  edgeEquiv := Equiv.ofBijective (E.edgeMap hdata)
    ⟨E.edgeMap_injective hdata, E.edgeMap_surjective hdata⟩
  atomKind_map a := by
    change data.incidence.atomKind (TopMolecule.atomEquiv data hdata
      ((TopMolecule.atomEquiv data hdata).symm (E.atomEquiv a))).1 = X.atomKind a
    rw [Equiv.apply_symm_apply]
    exact E.atomKind_map a
  edgeForm_map e := by
    obtain ⟨p, rfl⟩ := E.edge_has_port e
    change (TopMolecule.topMolecule data hdata).incidence.edgeForm
      (E.edgeMap hdata (X.portEdge p)) = X.edgeForm (X.portEdge p)
    rw [edgeMap_portEdge, TopMolecule.port_edgeForm, portEquiv_n2Port, E.edgeForm_map]
  portEdge_map p := (E.edgeMap_portEdge hdata p).symm
  portAtom_map p := by
    change (TopMolecule.topMolecule data hdata).incidence.portAtom (E.n2Port hdata p) =
      (TopMolecule.atomEquiv data hdata).symm (E.atomEquiv (X.portAtom p))
    apply (TopMolecule.atomEquiv data hdata).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, TopMolecule.atomOf_portAtom, portEquiv_n2Port, E.portAtom_map]
  portSide_map p := by
    change (TopMolecule.topMolecule data hdata).incidence.portSide (E.n2Port hdata p) =
      X.portSide p
    rw [(TopMolecule.port_incidence data hdata _).2.1, portEquiv_n2Port, E.portSide_map]

/-- The match reads every atom as its top-layer atom. -/
theorem toMatch_atomEquiv (a : X.Atom) :
    (TopMolecule.atomEquiv data hdata ((E.toMatch hdata).atomEquiv a)).1 = (E.atomEquiv a).1 := by
  change (TopMolecule.atomEquiv data hdata
    ((TopMolecule.atomEquiv data hdata).symm (E.atomEquiv a))).1 = _
  rw [Equiv.apply_symm_apply]

end TopEmbedding

/-! ## Incidence embeddings -/

/-- **An incidence embedding**: atoms and ports correspond bijectively and
edges injectively, with the same kinds, forms, incidences and sides. -/
structure IncidenceEmbedding (A B : RawIncidence) where
  atomEquiv : A.Atom ≃ B.Atom
  portEquiv : A.Port ≃ B.Port
  edgeMap : A.Edge → B.Edge
  edgeMap_injective : Function.Injective edgeMap
  atomKind_map : ∀ a, B.atomKind (atomEquiv a) = A.atomKind a
  edgeForm_map : ∀ e, B.edgeForm (edgeMap e) = A.edgeForm e
  portEdge_map : ∀ p, B.portEdge (portEquiv p) = edgeMap (A.portEdge p)
  portAtom_map : ∀ p, B.portAtom (portEquiv p) = atomEquiv (A.portAtom p)
  portSide_map : ∀ p, B.portSide (portEquiv p) = A.portSide p

namespace IncidenceEmbedding

variable {A B C : RawIncidence}

/-- An embedding followed by an isomorphism. -/
def transIso (μ : IncidenceEmbedding A B) (ι : RawIncidenceIso B C) : IncidenceEmbedding A C where
  atomEquiv := μ.atomEquiv.trans ι.atomEquiv
  portEquiv := μ.portEquiv.trans ι.portEquiv
  edgeMap e := ι.edgeEquiv (μ.edgeMap e)
  edgeMap_injective _ _ h := μ.edgeMap_injective (ι.edgeEquiv.injective h)
  atomKind_map a := (ι.atomKind_map _).trans (μ.atomKind_map a)
  edgeForm_map e := (ι.edgeForm_map _).trans (μ.edgeForm_map e)
  portEdge_map p := by
    change C.portEdge (ι.portEquiv (μ.portEquiv p)) = ι.edgeEquiv (μ.edgeMap (A.portEdge p))
    rw [ι.portEdge_map, μ.portEdge_map]
  portAtom_map p := by
    change C.portAtom (ι.portEquiv (μ.portEquiv p)) = ι.atomEquiv (μ.atomEquiv (A.portAtom p))
    rw [ι.portAtom_map, μ.portAtom_map]
  portSide_map p := (ι.portSide_map _).trans (μ.portSide_map p)

end IncidenceEmbedding

/-! ## The temporal top-layer cut -/

namespace LayerCutTop

variable (data : MoleculeData) (hdata : data.WellFormed)

/-- The temporal cut of the top layer (empty root lines kept). -/
abbrev cut : MoleculeData :=
  data.layerCutMoleculeData hdata data.layers.bounds.top

/-- Its atoms are the top-layer atoms. -/
def atomDecode : (cut data hdata).incidence.Atom ≃
    {a : data.incidence.Atom // a ∈ TopMolecule.topAtoms data} :=
  (data.layerCutAtomEquivIdentity data.layers.bounds.top).symm

/-- Its ports are the ports of the top-layer atoms. -/
def portDecode : (cut data hdata).incidence.Port ≃
    {p : data.incidence.Port // data.incidence.portAtom p ∈ TopMolecule.topAtoms data} :=
  (data.layerCutPortEquivIdentity data.layers.bounds.top).symm.trans
    (Equiv.subtypeEquivRight fun p =>
      (data.layers.mem_atomsAt data.layers.bounds.top (data.incidence.portAtom p)).symm)

theorem portAtom_decode (q : (cut data hdata).incidence.Port) :
    (atomDecode data hdata ((cut data hdata).incidence.portAtom q)).1 =
      data.incidence.portAtom (portDecode data hdata q).1 := by
  change ((data.layerCutAtomEquivIdentity data.layers.bounds.top).symm
    (data.layerCutAtomEquivIdentity data.layers.bounds.top
      (data.layerPortAtom data.layers.bounds.top
        ((data.layerCutPortEquivIdentity data.layers.bounds.top).symm q)))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem portSide_decode (q : (cut data hdata).incidence.Port) :
    (cut data hdata).incidence.portSide q = data.incidence.portSide (portDecode data hdata q).1 :=
  rfl

theorem atomKind_decode (a : (cut data hdata).incidence.Atom) :
    data.incidence.atomKind (atomDecode data hdata a).1 = (cut data hdata).incidence.atomKind a :=
  rfl

/-- Two ports of the cut share an edge exactly when their original ports do. -/
theorem portEdge_eq_iff (q q' : (cut data hdata).incidence.Port) :
    (cut data hdata).incidence.portEdge q = (cut data hdata).incidence.portEdge q' ↔
      data.incidence.portEdge (portDecode data hdata q).1 =
        data.incidence.portEdge (portDecode data hdata q').1 := by
  change data.layerCutEdgeEquivIdentity data.layers.bounds.top
      (data.layerPortCutEdge data.layers.bounds.top
        ((data.layerCutPortEquivIdentity data.layers.bounds.top).symm q)) =
    data.layerCutEdgeEquivIdentity data.layers.bounds.top
      (data.layerPortCutEdge data.layers.bounds.top
        ((data.layerCutPortEquivIdentity data.layers.bounds.top).symm q')) ↔ _
  rw [(data.layerCutEdgeEquivIdentity data.layers.bounds.top).injective.eq_iff]
  unfold MoleculeData.layerPortCutEdge
  constructor
  · intro h
    exact congrArg Subtype.val (Sum.inl.inj h)
  · intro h
    exact congrArg Sum.inl (Subtype.ext h)

include hdata in
/-- **The retained form of a top-layer edge** (Definition 8.1(3)): free on an
edge crossing the top layer, the original form otherwise. -/
theorem layerIncidentEdgeForm_top (edge : data.LayerIncidentEdge data.layers.bounds.top) :
    data.layerIncidentEdgeForm data.layers.bounds.top edge =
      if data.incidence.ToyCutCrosses (TopMolecule.topAtoms data) edge.1 then .nonemptyEnd .free
      else data.incidence.edgeForm edge.1 := by
  by_cases hcross : data.incidence.ToyCutCrosses (TopMolecule.topAtoms data) edge.1
  · rw [ite_eq_left hcross]
    obtain ⟨⟨p, hpe, hpA⟩, ⟨q, hqe, hqA⟩⟩ := hcross
    have hpq : p ≠ q := by
      rintro rfl
      exact hqA hpA
    have hpMem : p ∈ data.incidence.portsOfEdge edge.1 := (data.incidence.mem_portsOfEdge _ _).mpr hpe
    have hqMem : q ∈ data.incidence.portsOfEdge edge.1 := (data.incidence.mem_portsOfEdge _ _).mpr hqe
    have hbond : data.incidence.edgeForm edge.1 = .bond := by
      cases hform : data.incidence.edgeForm edge.1 with
      | bond => rfl
      | nonemptyEnd status =>
          have hcard := hdata.linePathWellFormed.nonemptyEndArity _ status hform
          exact absurd (Finset.card_le_one.mp (le_of_eq hcard) _ hpMem _ hqMem) hpq
      | emptyEnd =>
          have hcard := hdata.linePathWellFormed.emptyEndArity _ hform
          rw [Finset.card_eq_zero] at hcard
          rw [hcard] at hpMem
          exact absurd hpMem (Finset.notMem_empty _)
    exact data.layerIncidentEdgeForm_crossing _ edge ⟨hbond, ⟨p, hpMem, hpA⟩, ⟨q, hqMem, hqA⟩⟩
  · rw [ite_eq_right hcross]
    have hall : ∀ port ∈ data.incidence.portsOfEdge edge.1,
        data.incidence.portAtom port ∈ TopMolecule.topAtoms data := by
      intro port hport
      by_contra hout
      obtain ⟨r, hre, hrA⟩ := edge.2
      exact hcross ⟨⟨r, hre, hrA⟩, ⟨port, (data.incidence.mem_portsOfEdge _ _).mp hport, hout⟩⟩
    by_cases hbond : data.incidence.edgeForm edge.1 = .bond
    · rw [hbond]
      exact data.layerIncidentEdgeForm_internal _ edge ⟨hbond, hall⟩
    · exact data.layerIncidentEdgeForm_inherited _ edge hbond

/-- The form of the cut at a port: free on an edge crossing the top layer, the
original form otherwise. -/
theorem edgeForm_portEdge (q : (cut data hdata).incidence.Port) :
    (cut data hdata).incidence.edgeForm ((cut data hdata).incidence.portEdge q) =
      if data.incidence.ToyCutCrosses (TopMolecule.topAtoms data)
          (data.incidence.portEdge (portDecode data hdata q).1) then .nonemptyEnd .free
      else data.incidence.edgeForm (data.incidence.portEdge (portDecode data hdata q).1) := by
  change data.layerCutEdgeForm data.layers.bounds.top
      ((data.layerCutEdgeEquivIdentity data.layers.bounds.top).symm
        (data.layerCutEdgeEquivIdentity data.layers.bounds.top
          (data.layerPortCutEdge data.layers.bounds.top
            ((data.layerCutPortEquivIdentity data.layers.bounds.top).symm q)))) = _
  rw [Equiv.symm_apply_apply]
  unfold MoleculeData.layerPortCutEdge
  rw [MoleculeData.layerCutEdgeForm_inl, layerIncidentEdgeForm_top data hdata]
  rfl

end LayerCutTop

namespace TopEmbedding

variable {X : RawIncidence} {data : MoleculeData} (hdata : data.WellFormed)

/-- **An incidence embedding into the temporal top-layer cut is a top
embedding**, when every edge carries a port. -/
def ofLayerCut (μ : IncidenceEmbedding X (LayerCutTop.cut data hdata).incidence)
    (hport : ∀ e, ∃ p, X.portEdge p = e) : TopEmbedding X data where
  atomEquiv := μ.atomEquiv.trans (LayerCutTop.atomDecode data hdata)
  portEquiv := μ.portEquiv.trans (LayerCutTop.portDecode data hdata)
  portAtom_map p := by
    change (LayerCutTop.atomDecode data hdata (μ.atomEquiv (X.portAtom p))).1 =
      data.incidence.portAtom (LayerCutTop.portDecode data hdata (μ.portEquiv p)).1
    rw [← μ.portAtom_map]
    exact LayerCutTop.portAtom_decode data hdata _
  portSide_map p := (μ.portSide_map p).symm.trans (LayerCutTop.portSide_decode data hdata _)
  portEdge_eq_iff p q := by
    change X.portEdge p = X.portEdge q ↔
      data.incidence.portEdge (LayerCutTop.portDecode data hdata (μ.portEquiv p)).1 =
        data.incidence.portEdge (LayerCutTop.portDecode data hdata (μ.portEquiv q)).1
    rw [← LayerCutTop.portEdge_eq_iff, μ.portEdge_map, μ.portEdge_map]
    exact μ.edgeMap_injective.eq_iff.symm
  edge_has_port := hport
  atomKind_map a := (LayerCutTop.atomKind_decode data hdata _).trans (μ.atomKind_map a)
  edgeForm_map p := by
    change X.edgeForm (X.portEdge p) =
      if data.incidence.ToyCutCrosses (TopMolecule.topAtoms data)
          (data.incidence.portEdge (LayerCutTop.portDecode data hdata (μ.portEquiv p)).1) then
        .nonemptyEnd .free
      else data.incidence.edgeForm
        (data.incidence.portEdge (LayerCutTop.portDecode data hdata (μ.portEquiv p)).1)
    rw [← μ.edgeForm_map, ← μ.portEdge_map]
    exact LayerCutTop.edgeForm_portEdge data hdata _

end TopEmbedding

/-! ## The root padding -/

section Padding

variable (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0)

/-- The spectators of the padding carry no port: they have no atom. -/
theorem section15RootSpectators_noPort :
    IsEmpty (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence.Port :=
  ⟨fun p => (Identity.equivFin
    ((section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence.portAtom p)).elim0⟩

/-- **The molecule inside its root padding**: every atom and port, and every
edge injectively, with kinds, forms, incidences and sides. -/
def section15RootPaddingEmbedding :
    IncidenceEmbedding M.data.incidence (section15RootPadding M ell H noLinks).data.incidence where
  atomEquiv := section15RootPaddingAtomEquiv M ell H noLinks
  portEquiv :=
    letI := section15RootSpectators_noPort M ell H
    (Equiv.sumEmpty M.data.incidence.Port
        (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence.Port).symm.trans
      (RawIncidence.disjointUnionPortEquiv M.data.incidence
        (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence)
  edgeMap := RawIncidence.inlEdge M.data.incidence
    (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence
  edgeMap_injective := (RawIncidence.inlEdge _ _).injective
  atomKind_map a := RawIncidence.disjointUnion_atomKind_inl _ _ a
  edgeForm_map e := (section15RootPadding_original_edge M ell H noLinks e).1
  portEdge_map p := (section15RootPadding_original_port M ell H noLinks p).2.1
  portAtom_map p := (section15RootPadding_original_port M ell H noLinks p).1
  portSide_map p := (section15RootPadding_original_port M ell H noLinks p).2.2

end Padding

end
end Boltzmann.Estimates.Section15QuantitativeTree
