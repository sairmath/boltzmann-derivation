module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Flattening actual nested complete-component restrictions

The component reconstruction in Proposition 5.16, (5.61)--(5.64), locked
paper pp. 52--53, must recover actual molecule carriers, not merely their
labels or cardinalities.  Here the second selection is an arbitrary finite
set of components of the first canonical restriction.  Its original
component set is obtained through the proved component equivalence of that
restriction.  All five retained carriers are decoded literally, including
atom-free lines and links whose two endpoints are both retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical
open ComponentRestrictionConstruction

noncomputable section

private def restrictionSubtypeDecoderEquiv
    {A B : Type*} {outer flat : A → Prop} {inner : B → Prop}
    (naming : {a // outer a} ≃ B)
    (subset : ∀ a, flat a → outer a)
    (membership : ∀ b, inner b ↔ flat (naming.symm b).1) :
    {b // inner b} ≃ {a // flat a} where
  toFun b := ⟨(naming.symm b.1).1, (membership b.1).mp b.2⟩
  invFun a := ⟨naming ⟨a.1, subset a.1 a.2⟩,
    (membership _).mpr (by simpa only [Equiv.symm_apply_apply] using a.2)⟩
  left_inv b := by
    apply Subtype.ext
    change naming (naming.symm b.1) = b.1
    exact naming.apply_symm_apply b.1
  right_inv a := Subtype.ext
    (congrArg (fun original : {a // outer a} => original.1)
      (naming.symm_apply_apply ⟨a.1, subset a.1 a.2⟩))

private theorem restriction_decode_portEdge
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    (r.edgeEquiv.symm (target.incidence.portEdge port)).1 =
      source.incidence.portEdge (r.portEquiv.symm port).1 := by
  have mapped := r.portEdge_map (r.portEquiv.symm port)
  rw [r.portEquiv.apply_symm_apply] at mapped
  have decoded := congrArg (fun edge => (r.edgeEquiv.symm edge).1) mapped
  exact decoded.trans (congrArg Subtype.val
    (r.edgeEquiv.symm_apply_apply (r.portEquiv.symm port).edge))

private theorem restriction_decode_portAtom
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    (r.atomEquiv.symm (target.incidence.portAtom port)).1 =
      source.incidence.portAtom (r.portEquiv.symm port).1 := by
  have mapped := r.portAtom_map (r.portEquiv.symm port)
  rw [r.portEquiv.apply_symm_apply] at mapped
  have decoded := congrArg (fun atom => (r.atomEquiv.symm atom).1) mapped
  exact decoded.trans (congrArg Subtype.val
    (r.atomEquiv.symm_apply_apply (r.portEquiv.symm port).atom))

private theorem restriction_decode_lineOfEdge
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    (r.lineEquiv.symm (target.incidence.lineOfEdge edge)).1 =
      source.incidence.lineOfEdge (r.edgeEquiv.symm edge).1 := by
  have mapped := r.lineOfEdge_map (r.edgeEquiv.symm edge)
  rw [r.edgeEquiv.apply_symm_apply] at mapped
  have decoded := congrArg (fun line => (r.lineEquiv.symm line).1) mapped
  exact decoded.trans (congrArg Subtype.val
    (r.lineEquiv.symm_apply_apply ((r.edgeEquiv.symm edge).line r.sourceWellFormed)))

private theorem restriction_decode_bottomEnd
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (endEdge : target.incidence.BottomEnd) :
    (r.bottomEndEquiv.symm endEdge).1.1 = (r.edgeEquiv.symm endEdge.1).1 := by
  have mapped := r.bottomEndEquiv_edge (r.bottomEndEquiv.symm endEdge)
  rw [r.bottomEndEquiv.apply_symm_apply] at mapped
  have decoded := congrArg (fun edge => (r.edgeEquiv.symm edge).1) mapped
  simpa only [Equiv.symm_apply_apply] using decoded.symm

private theorem restriction_decode_linkEnds
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (link : target.incidence.Link) :
    Sym2.map (fun endEdge => (r.bottomEndEquiv.symm endEdge).1)
        (target.links.linkEnds link) =
      source.links.linkEnds (r.linkEquiv.symm link).1 := by
  have mapped := r.linkEnds_map (r.linkEquiv.symm link)
  rw [r.linkEquiv.apply_symm_apply] at mapped
  rw [mapped, Sym2.map_map]
  convert ComponentRestrictionLink.linkEnds_map_val (r.linkEquiv.symm link) using 1
  apply congrArg (fun f => Sym2.map f (r.linkEquiv.symm link).linkEnds)
  funext endEdge
  exact congrArg Subtype.val (r.bottomEndEquiv.symm_apply_apply endEdge)

private theorem restriction_decode_atomKind
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (atom : target.incidence.Atom) :
    target.incidence.atomKind atom = source.incidence.atomKind (r.atomEquiv.symm atom).1 := by
  simpa only [Equiv.apply_symm_apply] using r.atomKind_map (r.atomEquiv.symm atom)

private theorem restriction_decode_edgeForm
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    target.incidence.edgeForm edge = source.incidence.edgeForm (r.edgeEquiv.symm edge).1 := by
  simpa only [Equiv.apply_symm_apply] using r.edgeForm_map (r.edgeEquiv.symm edge)

private theorem restriction_decode_portSide
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    target.incidence.portSide port = source.incidence.portSide (r.portEquiv.symm port).1 := by
  simpa only [Equiv.apply_symm_apply] using r.portSide_map (r.portEquiv.symm port)

namespace ComponentRestrictionConstruction

variable {source : MoleculeData} (hsource : source.WellFormed)
    (outer : Finset source.incidence.MoleculeComponent)

private abbrev firstRestriction := canonicalComponentRestrictionRealization hsource outer
private abbrev middle := componentRestrictionData source hsource outer

/-- The literal original component set selected by a second canonical
restriction.  Its embedding is the existing exact component decoder. -/
def canonicalComponentRestrictionFlatteningComponents
    (inner : Finset (componentRestrictionData source hsource outer).incidence.MoleculeComponent) :
    Finset source.incidence.MoleculeComponent :=
  inner.map ⟨fun component =>
    ((firstRestriction hsource outer).moleculeComponentEquivSelectedSource component).1,
    fun _ _ equal => (firstRestriction hsource outer).moleculeComponentEquivSelectedSource.injective
      (Subtype.ext equal)⟩

variable (inner : Finset (middle hsource outer).incidence.MoleculeComponent)

private abbrev flat := canonicalComponentRestrictionFlatteningComponents hsource outer inner
private abbrev secondRestriction := canonicalComponentRestrictionRealization
  (firstRestriction hsource outer).targetWellFormed inner
private abbrev flatRestriction := canonicalComponentRestrictionRealization hsource
  (flat hsource outer inner)

private theorem flattened_subset : flat hsource outer inner ⊆ outer := by
  intro component member
  obtain ⟨original, _, rfl⟩ := Finset.mem_map.mp member
  exact ((firstRestriction hsource outer).moleculeComponentEquivSelectedSource original).2

private theorem flattened_component_mem (component : (middle hsource outer).incidence.MoleculeComponent) :
    ((firstRestriction hsource outer).moleculeComponentEquivSelectedSource component).1 ∈
        flat hsource outer inner ↔ component ∈ inner := by
  constructor
  · intro member
    obtain ⟨original, selected, equal⟩ := Finset.mem_map.mp member
    have same : original = component :=
      (firstRestriction hsource outer).moleculeComponentEquivSelectedSource.injective
        (Subtype.ext equal)
    exact same ▸ selected
  · intro member
    exact Finset.mem_map.mpr ⟨component, member, rfl⟩

private theorem flattened_edge_mem (edge : (middle hsource outer).incidence.Edge) :
    edge ∈ (middle hsource outer).edgesInMoleculeComponents inner ↔
      ((firstRestriction hsource outer).edgeEquiv.symm edge).1 ∈
        source.edgesInMoleculeComponents (flat hsource outer inner) := by
  rw [MoleculeData.mem_edgesInMoleculeComponents_iff,
    MoleculeData.mem_edgesInMoleculeComponents_iff]
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [← (firstRestriction hsource outer).moleculeComponentEquivSelectedSource_moleculeComponentOfEdge]
  exact (flattened_component_mem hsource outer inner _).symm

private theorem flattened_edge_subset :
    source.edgesInMoleculeComponents (flat hsource outer inner) ⊆
      source.edgesInMoleculeComponents outer := by
  intro edge member
  exact (source.mem_edgesInMoleculeComponents_iff outer edge).mpr
    (flattened_subset hsource outer inner
      ((source.mem_edgesInMoleculeComponents_iff _ edge).mp member))

private theorem flattened_atom_mem (atom : (middle hsource outer).incidence.Atom) :
    atom ∈ (middle hsource outer).atomsInMoleculeComponents inner ↔
      ((firstRestriction hsource outer).atomEquiv.symm atom).1 ∈
        source.atomsInMoleculeComponents (flat hsource outer inner) := by
  let r := firstRestriction hsource outer
  rw [MoleculeData.mem_atomsInMoleculeComponents_iff,
    MoleculeData.mem_atomsInMoleculeComponents_iff]
  constructor
  · rintro ⟨edge, side, selected, incidence⟩
    refine ⟨(r.edgeEquiv.symm edge).1, side,
      (source.mem_edgesInMoleculeComponents_iff _ _).mp
        ((flattened_edge_mem hsource outer inner edge).mp
          (((middle hsource outer).mem_edgesInMoleculeComponents_iff inner edge).mpr selected)), ?_⟩
    apply (r.edgeAtAtomOnSide_iff (r.atomEquiv.symm atom) side
      (r.edgeEquiv.symm edge)).mp
    simpa only [Equiv.apply_symm_apply] using incidence
  · rintro ⟨edge, side, selected, incidence⟩
    have retained := flattened_edge_subset hsource outer inner
      ((source.mem_edgesInMoleculeComponents_iff _ edge).mpr selected)
    let original : ComponentRestrictionEdge source outer := ⟨edge, retained⟩
    refine ⟨r.edgeEquiv original, side, ?_, ?_⟩
    · apply ((middle hsource outer).mem_edgesInMoleculeComponents_iff inner _).mp
      apply (flattened_edge_mem hsource outer inner _).mpr
      have decoded : ((firstRestriction hsource outer).edgeEquiv.symm
          (r.edgeEquiv original)).1 = edge :=
        congrArg Subtype.val (r.edgeEquiv.symm_apply_apply original)
      exact decoded.symm ▸ (source.mem_edgesInMoleculeComponents_iff _ edge).mpr selected
    · have mapped := (r.edgeAtAtomOnSide_iff (r.atomEquiv.symm atom) side original).mpr incidence
      simpa only [Equiv.apply_symm_apply] using mapped

private theorem flattened_atom_subset :
    source.atomsInMoleculeComponents (flat hsource outer inner) ⊆
      source.atomsInMoleculeComponents outer := by
  intro atom member
  obtain ⟨edge, side, selected, incidence⟩ :=
    (source.mem_atomsInMoleculeComponents_iff _ atom).mp member
  exact (source.mem_atomsInMoleculeComponents_iff outer atom).mpr
    ⟨edge, side, flattened_subset hsource outer inner selected, incidence⟩

private theorem flattened_port_mem (port : (middle hsource outer).incidence.Port) :
    port ∈ (middle hsource outer).portsInMoleculeComponents inner ↔
      ((firstRestriction hsource outer).portEquiv.symm port).1 ∈
        source.portsInMoleculeComponents (flat hsource outer inner) := by
  rw [MoleculeData.mem_portsInMoleculeComponents_iff,
    MoleculeData.mem_portsInMoleculeComponents_iff]
  change (middle hsource outer).EdgeInMoleculeComponents inner
      ((middle hsource outer).incidence.portEdge port) ↔
    source.EdgeInMoleculeComponents (flat hsource outer inner)
      (source.incidence.portEdge ((firstRestriction hsource outer).portEquiv.symm port).1)
  rw [← restriction_decode_portEdge (firstRestriction hsource outer) port]
  simpa only [MoleculeData.mem_edgesInMoleculeComponents_iff] using
    flattened_edge_mem hsource outer inner ((middle hsource outer).incidence.portEdge port)

private theorem flattened_port_subset :
    source.portsInMoleculeComponents (flat hsource outer inner) ⊆
      source.portsInMoleculeComponents outer := by
  intro port member
  exact (source.mem_portsInMoleculeComponents_iff outer port).mpr
    (flattened_subset hsource outer inner
      ((source.mem_portsInMoleculeComponents_iff _ port).mp member))

private theorem flattened_line_mem (line : (middle hsource outer).incidence.Line) :
    line ∈ (middle hsource outer).linesInMoleculeComponents
        (firstRestriction hsource outer).targetWellFormed.lineEndWellFormed inner ↔
      ((firstRestriction hsource outer).lineEquiv.symm line).1 ∈
        source.linesInMoleculeComponents hsource.lineEndWellFormed (flat hsource outer inner) := by
  let r := firstRestriction hsource outer
  let edge := r.targetWellFormed.lineEndWellFormed.bottomEndOf line
  have lineDecoded : (r.lineEquiv.symm line).1 =
      source.incidence.lineOfEdge (r.edgeEquiv.symm edge.1).1 := by
    rw [← r.targetWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line]
    exact restriction_decode_lineOfEdge r edge.1
  rw [MoleculeData.mem_linesInMoleculeComponents_iff,
    MoleculeData.mem_linesInMoleculeComponents_iff]
  change (middle hsource outer).incidence.moleculeComponentOfEdge edge.1 ∈ inner ↔
    source.incidence.moleculeComponentOfLine hsource.lineEndWellFormed
      (r.lineEquiv.symm line).1 ∈ flat hsource outer inner
  rw [lineDecoded,
    ← source.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      hsource.linePathWellFormed _ (r.edgeEquiv.symm edge.1).1 rfl,
    ← r.moleculeComponentEquivSelectedSource_moleculeComponentOfEdge edge.1]
  exact (flattened_component_mem hsource outer inner _).symm

private theorem flattened_line_subset :
    source.linesInMoleculeComponents hsource.lineEndWellFormed (flat hsource outer inner) ⊆
      source.linesInMoleculeComponents hsource.lineEndWellFormed outer := by
  intro line member
  exact (source.mem_linesInMoleculeComponents_iff hsource.lineEndWellFormed outer line).mpr
    (flattened_subset hsource outer inner
      ((source.mem_linesInMoleculeComponents_iff hsource.lineEndWellFormed _ line).mp member))

private theorem flattened_link_mem (link : (middle hsource outer).incidence.Link) :
    link ∈ (middle hsource outer).initialLinksInternalToMoleculeComponents inner ↔
      ((firstRestriction hsource outer).linkEquiv.symm link).1 ∈
        source.initialLinksInternalToMoleculeComponents (flat hsource outer inner) := by
  let r := firstRestriction hsource outer
  rw [MoleculeData.mem_initialLinksInternalToMoleculeComponents_iff,
    MoleculeData.mem_initialLinksInternalToMoleculeComponents_iff]
  constructor
  · intro internal endEdge incident
    change endEdge ∈ source.links.linkEnds (r.linkEquiv.symm link).1 at incident
    rw [← restriction_decode_linkEnds r link] at incident
    obtain ⟨targetEnd, targetIncident, equal⟩ := Sym2.mem_map.mp incident
    have selected := internal targetEnd targetIncident
    have decoded := (flattened_edge_mem hsource outer inner targetEnd.1).mp
      (((middle hsource outer).mem_edgesInMoleculeComponents_iff inner _).mpr selected)
    apply (source.mem_edgesInMoleculeComponents_iff _ endEdge.1).mp
    rw [← equal, restriction_decode_bottomEnd r targetEnd]
    exact decoded
  · intro internal targetEnd incident
    have sourceIncident : source.links.EndIncident (r.linkEquiv.symm link).1
        (r.bottomEndEquiv.symm targetEnd).1 := by
      change (r.bottomEndEquiv.symm targetEnd).1 ∈
        source.links.linkEnds (r.linkEquiv.symm link).1
      rw [← restriction_decode_linkEnds r link]
      exact Sym2.mem_map.mpr ⟨targetEnd, incident, rfl⟩
    have selected := internal (r.bottomEndEquiv.symm targetEnd).1 sourceIncident
    apply ((middle hsource outer).mem_edgesInMoleculeComponents_iff inner _).mp
    apply (flattened_edge_mem hsource outer inner targetEnd.1).mpr
    apply (source.mem_edgesInMoleculeComponents_iff _ _).mpr
    rwa [restriction_decode_bottomEnd r targetEnd] at selected

private theorem flattened_link_subset :
    source.initialLinksInternalToMoleculeComponents (flat hsource outer inner) ⊆
      source.initialLinksInternalToMoleculeComponents outer := by
  intro link member
  have internal := (source.mem_initialLinksInternalToMoleculeComponents_iff _ link).mp member
  apply (source.mem_initialLinksInternalToMoleculeComponents_iff outer link).mpr
  intro endEdge incident
  exact flattened_subset hsource outer inner (internal endEdge incident)

private def flattenedAtoms := restrictionSubtypeDecoderEquiv
  (firstRestriction hsource outer).atomEquiv
  (fun _ member => flattened_atom_subset hsource outer inner member)
  (flattened_atom_mem hsource outer inner)

private def flattenedEdges := restrictionSubtypeDecoderEquiv
  (firstRestriction hsource outer).edgeEquiv
  (fun _ member => flattened_edge_subset hsource outer inner member)
  (flattened_edge_mem hsource outer inner)

private def flattenedPorts := restrictionSubtypeDecoderEquiv
  (firstRestriction hsource outer).portEquiv
  (fun _ member => flattened_port_subset hsource outer inner member)
  (flattened_port_mem hsource outer inner)

private def flattenedLines := restrictionSubtypeDecoderEquiv
  (firstRestriction hsource outer).lineEquiv
  (fun _ member => flattened_line_subset hsource outer inner member)
  (flattened_line_mem hsource outer inner)

private def flattenedLinks := restrictionSubtypeDecoderEquiv
  (firstRestriction hsource outer).linkEquiv
  (fun _ member => flattened_link_subset hsource outer inner member)
  (flattened_link_mem hsource outer inner)

private def flatteningAtomEquiv := (secondRestriction hsource outer inner).atomEquiv.symm.trans
  ((flattenedAtoms hsource outer inner).trans (flatRestriction hsource outer inner).atomEquiv)

private def flatteningEdgeEquiv := (secondRestriction hsource outer inner).edgeEquiv.symm.trans
  ((flattenedEdges hsource outer inner).trans (flatRestriction hsource outer inner).edgeEquiv)

private def flatteningPortEquiv := (secondRestriction hsource outer inner).portEquiv.symm.trans
  ((flattenedPorts hsource outer inner).trans (flatRestriction hsource outer inner).portEquiv)

private def flatteningLineEquiv := (secondRestriction hsource outer inner).lineEquiv.symm.trans
  ((flattenedLines hsource outer inner).trans (flatRestriction hsource outer inner).lineEquiv)

private def flatteningLinkEquiv := (secondRestriction hsource outer inner).linkEquiv.symm.trans
  ((flattenedLinks hsource outer inner).trans (flatRestriction hsource outer inner).linkEquiv)

private theorem flattening_atom_decode
    (atom : (componentRestrictionData (middle hsource outer)
      (firstRestriction hsource outer).targetWellFormed inner).incidence.Atom) :
    ((flatRestriction hsource outer inner).atomEquiv.symm
        (flatteningAtomEquiv hsource outer inner atom)).1 =
      ((firstRestriction hsource outer).atomEquiv.symm
        ((secondRestriction hsource outer inner).atomEquiv.symm atom).1).1 := by
  exact congrArg Subtype.val ((flatRestriction hsource outer inner).atomEquiv.symm_apply_apply
    (flattenedAtoms hsource outer inner ((secondRestriction hsource outer inner).atomEquiv.symm atom)))

private theorem flattening_edge_decode
    (edge : (componentRestrictionData (middle hsource outer)
      (firstRestriction hsource outer).targetWellFormed inner).incidence.Edge) :
    ((flatRestriction hsource outer inner).edgeEquiv.symm
        (flatteningEdgeEquiv hsource outer inner edge)).1 =
      ((firstRestriction hsource outer).edgeEquiv.symm
        ((secondRestriction hsource outer inner).edgeEquiv.symm edge).1).1 := by
  exact congrArg Subtype.val ((flatRestriction hsource outer inner).edgeEquiv.symm_apply_apply
    (flattenedEdges hsource outer inner ((secondRestriction hsource outer inner).edgeEquiv.symm edge)))

private theorem flattening_port_decode
    (port : (componentRestrictionData (middle hsource outer)
      (firstRestriction hsource outer).targetWellFormed inner).incidence.Port) :
    ((flatRestriction hsource outer inner).portEquiv.symm
        (flatteningPortEquiv hsource outer inner port)).1 =
      ((firstRestriction hsource outer).portEquiv.symm
        ((secondRestriction hsource outer inner).portEquiv.symm port).1).1 := by
  exact congrArg Subtype.val ((flatRestriction hsource outer inner).portEquiv.symm_apply_apply
    (flattenedPorts hsource outer inner ((secondRestriction hsource outer inner).portEquiv.symm port)))

private theorem flattening_line_decode
    (line : (componentRestrictionData (middle hsource outer)
      (firstRestriction hsource outer).targetWellFormed inner).incidence.Line) :
    ((flatRestriction hsource outer inner).lineEquiv.symm
        (flatteningLineEquiv hsource outer inner line)).1 =
      ((firstRestriction hsource outer).lineEquiv.symm
        ((secondRestriction hsource outer inner).lineEquiv.symm line).1).1 := by
  exact congrArg Subtype.val ((flatRestriction hsource outer inner).lineEquiv.symm_apply_apply
    (flattenedLines hsource outer inner ((secondRestriction hsource outer inner).lineEquiv.symm line)))

private theorem flattening_link_decode
    (link : (componentRestrictionData (middle hsource outer)
      (firstRestriction hsource outer).targetWellFormed inner).incidence.Link) :
    ((flatRestriction hsource outer inner).linkEquiv.symm
        (flatteningLinkEquiv hsource outer inner link)).1 =
      ((firstRestriction hsource outer).linkEquiv.symm
        ((secondRestriction hsource outer inner).linkEquiv.symm link).1).1 := by
  exact congrArg Subtype.val ((flatRestriction hsource outer inner).linkEquiv.symm_apply_apply
    (flattenedLinks hsource outer inner ((secondRestriction hsource outer inner).linkEquiv.symm link)))

private def flatteningIncidenceIso :
    RawIncidenceIso
      (componentRestrictionData (middle hsource outer)
        (firstRestriction hsource outer).targetWellFormed inner).incidence
      (componentRestrictionData source hsource (flat hsource outer inner)).incidence where
  atomEquiv := flatteningAtomEquiv hsource outer inner
  edgeEquiv := flatteningEdgeEquiv hsource outer inner
  portEquiv := flatteningPortEquiv hsource outer inner
  lineEquiv := flatteningLineEquiv hsource outer inner
  linkEquiv := flatteningLinkEquiv hsource outer inner
  atomKind_map atom := by
    rw [restriction_decode_atomKind (flatRestriction hsource outer inner),
      restriction_decode_atomKind (secondRestriction hsource outer inner),
      restriction_decode_atomKind (firstRestriction hsource outer)]
    exact congrArg source.incidence.atomKind (flattening_atom_decode hsource outer inner atom)
  edgeForm_map edge := by
    rw [restriction_decode_edgeForm (flatRestriction hsource outer inner),
      restriction_decode_edgeForm (secondRestriction hsource outer inner),
      restriction_decode_edgeForm (firstRestriction hsource outer)]
    exact congrArg source.incidence.edgeForm (flattening_edge_decode hsource outer inner edge)
  portEdge_map port := by
    apply (flatRestriction hsource outer inner).edgeEquiv.symm.injective
    apply Subtype.ext
    rw [restriction_decode_portEdge (flatRestriction hsource outer inner),
      flattening_port_decode, flattening_edge_decode,
      restriction_decode_portEdge (secondRestriction hsource outer inner),
      restriction_decode_portEdge (firstRestriction hsource outer)]
  portAtom_map port := by
    apply (flatRestriction hsource outer inner).atomEquiv.symm.injective
    apply Subtype.ext
    rw [restriction_decode_portAtom (flatRestriction hsource outer inner),
      flattening_port_decode, flattening_atom_decode,
      restriction_decode_portAtom (secondRestriction hsource outer inner),
      restriction_decode_portAtom (firstRestriction hsource outer)]
  portSide_map port := by
    rw [restriction_decode_portSide (flatRestriction hsource outer inner),
      restriction_decode_portSide (secondRestriction hsource outer inner),
      restriction_decode_portSide (firstRestriction hsource outer)]
    exact congrArg source.incidence.portSide (flattening_port_decode hsource outer inner port)
  lineOfEdge_map edge := by
    apply (flatRestriction hsource outer inner).lineEquiv.symm.injective
    apply Subtype.ext
    rw [restriction_decode_lineOfEdge (flatRestriction hsource outer inner),
      flattening_edge_decode, flattening_line_decode,
      restriction_decode_lineOfEdge (secondRestriction hsource outer inner),
      restriction_decode_lineOfEdge (firstRestriction hsource outer)]

private theorem flattening_bottom_decode
    (endEdge : (componentRestrictionData (middle hsource outer)
      (firstRestriction hsource outer).targetWellFormed inner).incidence.BottomEnd) :
    ((flatRestriction hsource outer inner).bottomEndEquiv.symm
        ((flatteningIncidenceIso hsource outer inner).bottomEndEquiv endEdge)).1 =
      ((firstRestriction hsource outer).bottomEndEquiv.symm
        ((secondRestriction hsource outer inner).bottomEndEquiv.symm endEdge).1).1 := by
  apply Subtype.ext
  rw [restriction_decode_bottomEnd (flatRestriction hsource outer inner),
    RawIncidenceIso.coe_bottomEndEquiv]
  change ((flatRestriction hsource outer inner).edgeEquiv.symm
      (flatteningEdgeEquiv hsource outer inner endEdge.1)).1 = _
  rw [flattening_edge_decode,
    restriction_decode_bottomEnd (firstRestriction hsource outer),
    restriction_decode_bottomEnd (secondRestriction hsource outer inner)]

/-- Two actual canonical whole-component restrictions flatten to the single
restriction at their decoded original component set.  The isomorphism uses
all five literal carrier decoders and preserves the exact initial-link pair. -/
def canonicalComponentRestrictionFlatteningDataIso :
    MoleculeDataIso
      (componentRestrictionData (componentRestrictionData source hsource outer)
        (canonicalComponentRestrictionRealization hsource outer).targetWellFormed inner)
      (componentRestrictionData source hsource
        (canonicalComponentRestrictionFlatteningComponents hsource outer inner)) where
  incidenceIso := flatteningIncidenceIso hsource outer inner
  bounds_eq := rfl
  atomLayer_map atom := by
    change (source.layers.atomLayer
      (((flatRestriction hsource outer inner).atomEquiv.symm
        (flatteningAtomEquiv hsource outer inner atom)).1)).1 =
      (source.layers.atomLayer
        (((firstRestriction hsource outer).atomEquiv.symm
          ((secondRestriction hsource outer inner).atomEquiv.symm atom).1).1)).1
    rw [flattening_atom_decode]
  startLayer_map line := by
    change (source.layers.startLayer
      (((flatRestriction hsource outer inner).lineEquiv.symm
        (flatteningLineEquiv hsource outer inner line)).1)).1 =
      (source.layers.startLayer
        (((firstRestriction hsource outer).lineEquiv.symm
          ((secondRestriction hsource outer inner).lineEquiv.symm line).1).1)).1
    rw [flattening_line_decode]
  finishLayer_map line := by
    change FinishLayer.exactCode (source.layers.finishLayer
      (((flatRestriction hsource outer inner).lineEquiv.symm
        (flatteningLineEquiv hsource outer inner line)).1)) =
      FinishLayer.exactCode (source.layers.finishLayer
        (((firstRestriction hsource outer).lineEquiv.symm
          ((secondRestriction hsource outer inner).lineEquiv.symm line).1).1))
    rw [flattening_line_decode]
  linkEnds_map link := by
    let r₁ := firstRestriction hsource outer
    let r₂ := secondRestriction hsource outer inner
    let rF := flatRestriction hsource outer inner
    let raw := flatteningIncidenceIso hsource outer inner
    let decode : (componentRestrictionData source hsource (flat hsource outer inner)
        ).incidence.BottomEnd → source.incidence.BottomEnd :=
      fun endEdge => (rF.bottomEndEquiv.symm endEdge).1
    have injective : Function.Injective decode := by
      intro first second equal
      exact rF.bottomEndEquiv.symm.injective (Subtype.ext equal)
    apply Sym2.map.injective injective
    rw [restriction_decode_linkEnds rF, Sym2.map_map]
    change source.links.linkEnds (rF.linkEquiv.symm
        (flatteningLinkEquiv hsource outer inner link)).1 =
      Sym2.map (fun endEdge => decode (raw.bottomEndEquiv endEdge))
        ((componentRestrictionData (middle hsource outer) r₁.targetWellFormed inner
          ).links.linkEnds link)
    rw [flattening_link_decode]
    have decoded : (fun endEdge => decode (raw.bottomEndEquiv endEdge)) =
        (fun endEdge => (r₁.bottomEndEquiv.symm (r₂.bottomEndEquiv.symm endEdge).1).1) := by
      funext endEdge
      exact flattening_bottom_decode hsource outer inner endEdge
    rw [decoded]
    calc
      source.links.linkEnds (r₁.linkEquiv.symm (r₂.linkEquiv.symm link).1).1 =
          Sym2.map (fun endEdge => (r₁.bottomEndEquiv.symm endEdge).1)
            ((middle hsource outer).links.linkEnds (r₂.linkEquiv.symm link).1) :=
        (restriction_decode_linkEnds r₁ (r₂.linkEquiv.symm link).1).symm
      _ = Sym2.map (fun endEdge => (r₁.bottomEndEquiv.symm endEdge).1)
          (Sym2.map (fun endEdge => (r₂.bottomEndEquiv.symm endEdge).1)
            ((componentRestrictionData (middle hsource outer) r₁.targetWellFormed inner
              ).links.linkEnds link)) :=
        congrArg (Sym2.map (fun endEdge => (r₁.bottomEndEquiv.symm endEdge).1))
          (restriction_decode_linkEnds r₂ link).symm
      _ = _ := Sym2.map_map _

/-- Flattening preserves the actual original line identity after both
canonical names are decoded.  This includes atom-free lines and empty selections. -/
theorem canonicalComponentRestrictionFlatteningDataIso_line_source
    (line : (componentRestrictionData (componentRestrictionData source hsource outer)
      (canonicalComponentRestrictionRealization hsource outer).targetWellFormed inner
        ).incidence.Line) :
    ((componentRestrictionLineNaming source hsource
      (canonicalComponentRestrictionFlatteningComponents hsource outer inner)).symm
        ((canonicalComponentRestrictionFlatteningDataIso hsource outer inner
          ).incidenceIso.lineEquiv line)).1 =
      ((componentRestrictionLineNaming source hsource outer).symm
        ((componentRestrictionLineNaming (componentRestrictionData source hsource outer)
          (canonicalComponentRestrictionRealization hsource outer).targetWellFormed inner
            ).symm line).1).1 :=
  flattening_line_decode hsource outer inner line

end ComponentRestrictionConstruction

end

end Boltzmann.Molecule
