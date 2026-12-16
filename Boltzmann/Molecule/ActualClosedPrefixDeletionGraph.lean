module

public import Boltzmann.Molecule.ODeletionAtomLineTransport
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.Section10.RegularClosedPrefixPaths
public import Boltzmann.Combinatorics.MultigraphIsoInsertEdge

/-!
# The actual closed-prefix line graph through one O-deletion

Proposition 12.9(8), proof Part3, printed138--139 of arXiv:2408.07818v3.
The actual surgery retains all line vertices and all original prefix atom
edges except its literal site. If that site belongs to the closed prefix,
the source is the target with ONE edge added at its same two particle
lines. If the site lies outside, the prefix graph is unchanged up to the
same actual line and retained atom names. Initial-link support and root
crossing have their literal actual readers.

This only establishes the representation for the add-back argument. It
does not identify its cycle branch with Definition3.19, count single
roots, assign thin layers, or claim P12.9(8). Empty line vertices and all
initial-link identities are retained. No full/fixed/F hypothesis occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Boltzmann.Combinatorics

noncomputable section

variable {source target : MoleculeData}

private theorem c2630_prefix_member_iff (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds) (atom : RetainedODeletionAtom deletion.site) :
    deletion.atomEquiv atom ∈ target.layers.regularClosedPrefixAtoms
        (AtomLayer.cast deletion.bounds_eq upper) ↔
      atom.val ∈ source.layers.regularClosedPrefixAtoms upper := by
  simp only [LayerData.mem_regularClosedPrefixAtoms, deletion.atomLayer_map,
    AtomLayer.val_cast]

private def c2630_prefixAtomEquiv (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds) :
    {atom : source.incidence.Atom //
      atom ∈ (source.layers.regularClosedPrefixAtoms upper).erase deletion.site.atom} ≃
    {atom : target.incidence.Atom // atom ∈ target.layers.regularClosedPrefixAtoms
      (AtomLayer.cast deletion.bounds_eq upper)} where
  toFun atom :=
    ⟨deletion.atomEquiv ⟨atom.val, (Finset.mem_erase.mp atom.property).1⟩,
      (c2630_prefix_member_iff deletion upper _).mpr
        (Finset.mem_erase.mp atom.property).2⟩
  invFun atom :=
    ⟨(deletion.atomEquiv.symm atom.val).val,
      Finset.mem_erase.mpr ⟨(deletion.atomEquiv.symm atom.val).property,
        (c2630_prefix_member_iff deletion upper _).mp (by
          simpa only [Equiv.apply_symm_apply] using atom.property)⟩⟩
  left_inv atom := by
    apply Subtype.ext
    exact congrArg (fun kept : RetainedODeletionAtom deletion.site => kept.val)
      (deletion.atomEquiv.symm_apply_apply
      ⟨atom.val, (Finset.mem_erase.mp atom.property).1⟩)
  right_inv atom := by
    apply Subtype.ext
    exact deletion.atomEquiv.apply_symm_apply atom.val

private theorem c2630_endpoints_map (deletion : ODeletion source target)
    (atom : RetainedODeletionAtom deletion.site) :
    target.incidence.lineEndpoints deletion.targetWellFormed.atomsHaveTwoBottomPorts
        (deletion.atomEquiv atom) =
      Sym2.map deletion.lineEquiv
        (source.incidence.lineEndpoints deletion.sourceWellFormed.atomsHaveTwoBottomPorts
          atom.val) := by
  apply Sym2.ext
  intro line
  rw [target.incidence.mem_lineEndpoints_iff_atomOnLine
    deletion.targetWellFormed.linePathWellFormed
    deletion.targetWellFormed.atomsHaveTwoTopPorts
    deletion.targetWellFormed.atomsHaveTwoBottomPorts]
  constructor
  · intro incident
    have original := (deletion.atomOnLine_atomEquiv_iff atom
      (deletion.lineEquiv.symm line)).mp (by
        simpa only [Equiv.apply_symm_apply] using incident)
    exact Sym2.mem_map.mpr ⟨deletion.lineEquiv.symm line,
      (source.incidence.mem_lineEndpoints_iff_atomOnLine
        deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.atomsHaveTwoTopPorts
        deletion.sourceWellFormed.atomsHaveTwoBottomPorts atom.val _).mpr original,
      deletion.lineEquiv.apply_symm_apply line⟩
  · intro member
    obtain ⟨original, originalMember, named⟩ := Sym2.mem_map.mp member
    have originalOn := (source.incidence.mem_lineEndpoints_iff_atomOnLine
      deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.atomsHaveTwoTopPorts
      deletion.sourceWellFormed.atomsHaveTwoBottomPorts atom.val original).mp originalMember
    exact named ▸ (deletion.atomOnLine_atomEquiv_iff atom original).mpr originalOn

/-- The SAME actual line map and retained atom map identify the target
closed-prefix graph with the source closed-prefix atom edges after erasing
precisely the actual site. All original line vertices remain. -/
def closedPrefixLineGraphIso (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds) :
    FiniteUndirectedMultigraphIso
      ((source.incidence.lineCollisionGraph
        deletion.sourceWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          ((source.layers.regularClosedPrefixAtoms upper).erase deletion.site.atom))
      ((target.incidence.lineCollisionGraph
        deletion.targetWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          (target.layers.regularClosedPrefixAtoms (AtomLayer.cast deletion.bounds_eq upper))) where
  vertexEquiv := deletion.lineEquiv
  edgeEquiv := c2630_prefixAtomEquiv deletion upper
  endpoints_map atom := c2630_endpoints_map deletion
    ⟨atom.val, (Finset.mem_erase.mp atom.property).1⟩

/-- A deletion above the queried closed prefix changes no selected atom
edge. The actual graph still uses the SAME original line equivalence. -/
def closedPrefixLineGraphIso_of_site_not_mem (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds)
    (outside : deletion.site.atom ∉ source.layers.regularClosedPrefixAtoms upper) :
    FiniteUndirectedMultigraphIso
      ((source.incidence.lineCollisionGraph
        deletion.sourceWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          (source.layers.regularClosedPrefixAtoms upper))
      ((target.incidence.lineCollisionGraph
        deletion.targetWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          (target.layers.regularClosedPrefixAtoms (AtomLayer.cast deletion.bounds_eq upper))) := by
  let retained :
      {atom : source.incidence.Atom // atom ∈ source.layers.regularClosedPrefixAtoms upper} ≃
      {atom : source.incidence.Atom //
        atom ∈ (source.layers.regularClosedPrefixAtoms upper).erase deletion.site.atom} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by
      simp only [Equiv.refl_apply, Finset.erase_eq_self.mpr outside])
  exact {
    vertexEquiv := deletion.lineEquiv
    edgeEquiv := retained.trans (c2630_prefixAtomEquiv deletion upper)
    endpoints_map := fun atom => c2630_endpoints_map deletion
      ⟨(retained atom).val, (Finset.mem_erase.mp (retained atom).property).1⟩ }

private def c2630_addBackEdges (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds)
    (inside : deletion.site.atom ∈ source.layers.regularClosedPrefixAtoms upper) :
    Option {atom : source.incidence.Atom //
      atom ∈ (source.layers.regularClosedPrefixAtoms upper).erase deletion.site.atom} ≃
      {atom : source.incidence.Atom // atom ∈ source.layers.regularClosedPrefixAtoms upper} := by
  let decode : Option {atom : source.incidence.Atom //
      atom ∈ (source.layers.regularClosedPrefixAtoms upper).erase deletion.site.atom} →
      {atom : source.incidence.Atom // atom ∈ source.layers.regularClosedPrefixAtoms upper}
    | none => ⟨deletion.site.atom, inside⟩
    | some atom => ⟨atom.val, (Finset.mem_erase.mp atom.property).2⟩
  apply Equiv.ofBijective decode
  constructor
  · intro first second equal
    cases first with
    | none =>
      cases second with
      | none => rfl
      | some atom =>
        exact False.elim ((Finset.mem_erase.mp atom.property).1
          (congrArg Subtype.val equal).symm)
    | some atom =>
      cases second with
      | none =>
        exact False.elim ((Finset.mem_erase.mp atom.property).1
          (congrArg Subtype.val equal))
      | some other =>
        have values : atom.val = other.val := congrArg
          (fun x : {a : source.incidence.Atom //
            a ∈ source.layers.regularClosedPrefixAtoms upper} => x.val) equal
        exact congrArg some (Subtype.ext values)
  · intro atom
    by_cases same : atom.val = deletion.site.atom
    · exact ⟨none, Subtype.ext same.symm⟩
    · exact ⟨some ⟨atom.val, Finset.mem_erase.mpr ⟨same, atom.property⟩⟩, rfl⟩

private def c2630_addBackGraphIso (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds)
    (inside : deletion.site.atom ∈ source.layers.regularClosedPrefixAtoms upper) :
    let pair := source.incidence.bottomPortPair
      deletion.sourceWellFormed.atomsHaveTwoBottomPorts deletion.site.atom
    FiniteUndirectedMultigraphIso
      (((source.incidence.lineCollisionGraph
        deletion.sourceWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          ((source.layers.regularClosedPrefixAtoms upper).erase deletion.site.atom)).insertEdge
            (source.incidence.lineOfEdge (source.incidence.portEdge pair.first))
            (source.incidence.lineOfEdge (source.incidence.portEdge pair.second)))
      ((source.incidence.lineCollisionGraph
        deletion.sourceWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          (source.layers.regularClosedPrefixAtoms upper)) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := c2630_addBackEdges deletion upper inside
  endpoints_map edge := by
    cases edge <;> rfl

/-- If the actual site lies in the queried closed prefix, adding ONE
edge between its SAME two transported particle lines recovers the source
prefix graph. The new edge is `none`; each actual retained atom is an old
edge under `some`. No bond-splice or atomless boundary case is discarded. -/
def closedPrefixLineGraphIso_insertEdge_of_site_mem (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds)
    (inside : deletion.site.atom ∈ source.layers.regularClosedPrefixAtoms upper) :
    let pair := source.incidence.bottomPortPair
      deletion.sourceWellFormed.atomsHaveTwoBottomPorts deletion.site.atom
    FiniteUndirectedMultigraphIso
      ((source.incidence.lineCollisionGraph
        deletion.sourceWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          (source.layers.regularClosedPrefixAtoms upper))
      (((target.incidence.lineCollisionGraph
        deletion.targetWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          (target.layers.regularClosedPrefixAtoms (AtomLayer.cast deletion.bounds_eq upper))).insertEdge
            (deletion.lineEquiv
              (source.incidence.lineOfEdge (source.incidence.portEdge pair.first)))
            (deletion.lineEquiv
              (source.incidence.lineOfEdge (source.incidence.portEdge pair.second)))) := by
  let pair := source.incidence.bottomPortPair
    deletion.sourceWellFormed.atomsHaveTwoBottomPorts deletion.site.atom
  exact (c2630_addBackGraphIso deletion upper inside).symm.trans
    ((deletion.closedPrefixLineGraphIso upper).insertEdge
      (source.incidence.lineOfEdge (source.incidence.portEdge pair.first))
      (source.incidence.lineOfEdge (source.incidence.portEdge pair.second)))

/-- The queried crossing-root carrier is transported by the actual
original lifespans, including the root sentinel and empty particle lines. -/
theorem lineCrossesAt_map_iff (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds) (line : source.incidence.Line) :
    target.layers.LineCrossesAt (deletion.lineEquiv line)
        (AtomLayer.cast deletion.bounds_eq upper) ↔
      source.layers.LineCrossesAt line upper := by
  simp only [LayerData.LineCrossesAt, deletion.startLayer_map,
    deletion.finishLayer_map, AtomLayer.val_cast, FinishLayer.strictlyAfter_cast]

private theorem c2630_linkLines_map (deletion : ODeletion source target)
    (link : source.incidence.Link) :
    target.links.linkLines deletion.targetWellFormed.lineEndWellFormed
        (deletion.linkEquiv link) =
      Sym2.map deletion.lineEquiv
        (source.links.linkLines deletion.sourceWellFormed.lineEndWellFormed link) := by
  obtain ⟨⟨first, second⟩, ends⟩ := Sym2.mk_surjective (source.links.linkEnds link)
  change Sym2.mk first second = source.links.linkEnds link at ends
  unfold InitialLinkData.linkLines
  rw [deletion.linkEnds_map, ← ends]
  simp only [Sym2.map_mk,
    RawIncidence.LineEndWellFormed.bottomEndPairEquivLinePair_apply_mk,
    deletion.bottomEndEquiv_edge, deletion.lineOfEdge_map]

/-- Initial-link support is identical through the actual line map. This
uses EVERY real link identity and its genuine mapped bottom-end pair,
including shared endpoints and diagonal links, without a source-F premise. -/
theorem lineHasInitialLink_map_iff (deletion : ODeletion source target)
    (line : source.incidence.Line) :
    target.LineHasInitialLink deletion.targetWellFormed (deletion.lineEquiv line) ↔
      source.LineHasInitialLink deletion.sourceWellFormed line := by
  constructor
  · rintro ⟨link, incident⟩
    obtain ⟨original, rfl⟩ := deletion.linkEquiv.surjective link
    change deletion.lineEquiv line ∈ target.links.linkLines
      deletion.targetWellFormed.lineEndWellFormed (deletion.linkEquiv original) at incident
    rw [c2630_linkLines_map deletion, Sym2.mem_map] at incident
    obtain ⟨other, member, same⟩ := incident
    refine ⟨original, ?_⟩
    change line ∈ source.links.linkLines deletion.sourceWellFormed.lineEndWellFormed original
    rwa [deletion.lineEquiv.injective same] at member
  · rintro ⟨link, incident⟩
    refine ⟨deletion.linkEquiv link, ?_⟩
    change deletion.lineEquiv line ∈ target.links.linkLines
      deletion.targetWellFormed.lineEndWellFormed (deletion.linkEquiv link)
    rw [c2630_linkLines_map deletion]
    exact Sym2.mem_map.mpr ⟨line, incident, rfl⟩

end

end Boltzmann.Molecule.ODeletion
