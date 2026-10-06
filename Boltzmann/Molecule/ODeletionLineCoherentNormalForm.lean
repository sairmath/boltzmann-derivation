module

public import Boltzmann.Molecule.AllODeletionNormalForm
public import Boltzmann.Molecule.DeletedClusterGraphIsomorphism

/-!
# Line-coherent normal forms for certified O-deletion

This module isolates the exact local confluence boundary behind the
all-O-deletion normal form used by the canonical Penrose wiring.

First, certified one-step deletion is shown to be contravariantly natural in
its source: precomposing by an exact `MoleculeDataIso` changes neither the
concrete deletion target nor any surgery content.  The construction transports
the O-deletion site, all retained carriers, particle lines, layer data, end
data, initial links, and maximal O-serial segments.  Its particle-line map is
the inverse source renaming followed by the original deletion map.

Second, `ODeletionLineCoherentTerminalDiamondCriterion` asks only for local
peaks from one literal source to admit terminal completions whose exact target
isomorphism respects the two inherited particle-line maps.  Termination is
already intrinsic because every step removes one O-atom.  A Newman-style
induction, together with the source-isomorphism transport above, proves that
this local criterion implies `AllODeletionIsoNormalFormCriterion` for arbitrary
complete paths from arbitrary isomorphic sources.

No inhabitant of the local diamond criterion is asserted.  In particular,
this module removes the global normal-form criterion as a primitive premise,
but it does not manufacture the still-missing local port/line/layer/link
diamond for O-surgery and does not assert deletion existence for an arbitrary
molecule.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidenceIso

/-- Exact incidence renaming preserves an oriented serial passage through an
O-atom. -/
theorem oSerialNext {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {lower upper : source.Edge}
    (h : source.OSerialNext lower upper) :
    target.OSerialNext (iso.edgeEquiv lower) (iso.edgeEquiv upper) := by
  rcases h with ⟨atom, hO, hserial⟩
  exact ⟨iso.atomEquiv atom, (iso.atomKind_map atom).trans hO,
    iso.serialAt hserial⟩

/-- Exact incidence renaming preserves unoriented O-serial adjacency. -/
theorem oSerialAdjacent {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {first second : source.Edge}
    (h : source.OSerialAdjacent first second) :
    target.OSerialAdjacent (iso.edgeEquiv first) (iso.edgeEquiv second) := by
  rcases h with h | h
  · exact Or.inl (iso.oSerialNext h)
  · exact Or.inr (iso.oSerialNext h)

/-- Exact incidence renaming preserves generated maximal O-serial
membership. -/
theorem sameMaximalOvSegment {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {first second : source.Edge}
    (h : source.SameMaximalOvSegment first second) :
    target.SameMaximalOvSegment
      (iso.edgeEquiv first) (iso.edgeEquiv second) := by
  induction h with
  | refl => exact target.sameMaximalOvSegment_refl _
  | tail hpath hstep ih => exact ih.tail (iso.oSerialAdjacent hstep)

/-- Exact incidence renaming preserves and reflects generated maximal
O-serial membership. -/
theorem sameMaximalOvSegment_map_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (first second : source.Edge) :
    target.SameMaximalOvSegment
        (iso.edgeEquiv first) (iso.edgeEquiv second) ↔
      source.SameMaximalOvSegment first second :=
  ⟨fun h ↦ by
      simpa [RawIncidenceIso.symm] using iso.symm.sameMaximalOvSegment h,
    iso.sameMaximalOvSegment⟩

end RawIncidenceIso

namespace OStrandAt

/-- Transport one oriented O-deletion strand across exact incidence
renaming. -/
def mapOfIso {source target : RawIncidence} {atom : source.Atom}
    (iso : RawIncidenceIso source target) (strand : OStrandAt source atom) :
    OStrandAt target (iso.atomEquiv atom) where
  lower := iso.edgeEquiv strand.lower
  upper := iso.edgeEquiv strand.upper
  serial := iso.serialAt strand.serial

end OStrandAt

namespace ODeletionSite

/-- Transport an exact O-deletion site across exact incidence renaming. -/
def mapOfIso {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (site : ODeletionSite source) :
    ODeletionSite target where
  atom := iso.atomEquiv site.atom
  isO := (iso.atomKind_map site.atom).trans site.isO
  first := site.first.mapOfIso iso
  second := site.second.mapOfIso iso
  bottom_edges edge := by
    let sourceEdge := iso.edgeEquiv.symm edge
    have hincidence := iso.edgeAtAtomOnSide_iff
      site.atom .bottom sourceEdge
    rw [iso.edgeEquiv.apply_symm_apply] at hincidence
    rw [hincidence, site.bottom_edges sourceEdge]
    simp only [sourceEdge, OStrandAt.mapOfIso, Equiv.symm_apply_eq]
  top_edges edge := by
    let sourceEdge := iso.edgeEquiv.symm edge
    have hincidence := iso.edgeAtAtomOnSide_iff
      site.atom .top sourceEdge
    rw [iso.edgeEquiv.apply_symm_apply] at hincidence
    rw [hincidence, site.top_edges sourceEdge]
    simp only [sourceEdge, OStrandAt.mapOfIso, Equiv.symm_apply_eq]
  four_edges := by
    have hfinset :
        ({iso.edgeEquiv site.first.lower,
            iso.edgeEquiv site.first.upper,
            iso.edgeEquiv site.second.lower,
            iso.edgeEquiv site.second.upper} : Finset target.Edge) =
          Finset.map iso.edgeEquiv.toEmbedding site.removedEdges := by
      ext edge
      simp [ODeletionSite.removedEdges]
    change
      ({iso.edgeEquiv site.first.lower,
          iso.edgeEquiv site.first.upper,
          iso.edgeEquiv site.second.lower,
          iso.edgeEquiv site.second.upper} : Finset target.Edge).card = 4
    rw [hfinset, Finset.card_map]
    exact site.four_edges
  distinct_lines := by
    simp only [OStrandAt.mapOfIso, iso.lineOfEdge_map]
    exact fun equality ↦ site.distinct_lines
      (iso.lineEquiv.injective equality)

@[simp]
theorem mapOfIso_atom {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (site : ODeletionSite source) :
    (site.mapOfIso iso).atom = iso.atomEquiv site.atom :=
  rfl

@[simp]
theorem mem_removedEdges_mapOfIso_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (site : ODeletionSite source)
    (edge : source.Edge) :
    iso.edgeEquiv edge ∈ (site.mapOfIso iso).removedEdges ↔
      edge ∈ site.removedEdges := by
  simp [ODeletionSite.removedEdges, ODeletionSite.mapOfIso,
    OStrandAt.mapOfIso]

end ODeletionSite

namespace ODeletion

private def retainedAtomEquivOfSourceIso
    {source renamed : RawIncidence}
    (iso : RawIncidenceIso source renamed) (site : ODeletionSite source) :
    RetainedODeletionAtom site ≃
      RetainedODeletionAtom (site.mapOfIso iso) :=
  Equiv.subtypeEquiv iso.atomEquiv (fun atom ↦ by
    simp [ODeletionSite.mapOfIso])

private def retainedEdgeEquivOfSourceIso
    {source renamed : RawIncidence}
    (iso : RawIncidenceIso source renamed) (site : ODeletionSite source) :
    RetainedODeletionEdge site ≃
      RetainedODeletionEdge (site.mapOfIso iso) :=
  Equiv.subtypeEquiv iso.edgeEquiv (fun edge ↦ by
    rw [ODeletionSite.mem_removedEdges_mapOfIso_iff])

private def retainedPortEquivOfSourceIso
    {source renamed : RawIncidence}
    (iso : RawIncidenceIso source renamed) (site : ODeletionSite source) :
    RetainedODeletionPort site ≃
      RetainedODeletionPort (site.mapOfIso iso) :=
  Equiv.subtypeEquiv iso.portEquiv (fun port ↦ by
    rw [iso.portAtom_map]
    simp [ODeletionSite.mapOfIso])

@[simp]
private theorem retainedAtomEquivOfSourceIso_apply_val
    {source renamed : RawIncidence}
    (iso : RawIncidenceIso source renamed) (site : ODeletionSite source)
    (atom : RetainedODeletionAtom site) :
    (retainedAtomEquivOfSourceIso iso site atom).1 =
      iso.atomEquiv atom.1 :=
  rfl

@[simp]
private theorem retainedAtomEquivOfSourceIso_symm_apply_val
    {source renamed : RawIncidence}
    (iso : RawIncidenceIso source renamed) (site : ODeletionSite source)
    (atom : RetainedODeletionAtom (site.mapOfIso iso)) :
    ((retainedAtomEquivOfSourceIso iso site).symm atom).1 =
      iso.atomEquiv.symm atom.1 :=
  rfl

@[simp]
private theorem retainedEdgeEquivOfSourceIso_symm_apply_val
    {source renamed : RawIncidence}
    (iso : RawIncidenceIso source renamed) (site : ODeletionSite source)
    (edge : RetainedODeletionEdge (site.mapOfIso iso)) :
    ((retainedEdgeEquivOfSourceIso iso site).symm edge).1 =
      iso.edgeEquiv.symm edge.1 :=
  rfl

@[simp]
private theorem retainedPortEquivOfSourceIso_symm_apply_val
    {source renamed : RawIncidence}
    (iso : RawIncidenceIso source renamed) (site : ODeletionSite source)
    (port : RetainedODeletionPort (site.mapOfIso iso)) :
    ((retainedPortEquivOfSourceIso iso site).symm port).1 =
      iso.portEquiv.symm port.1 :=
  rfl

/-- Precompose a certified O-deletion by an exact isomorphism of its source,
without changing its concrete target. -/
def precomposeSourceIso
    {source renamed target : MoleculeData}
    (iso : MoleculeDataIso source renamed)
    (deletion : ODeletion source target) :
    ODeletion renamed target where
  sourceWellFormed := iso.wellFormed deletion.sourceWellFormed
  targetWellFormed := deletion.targetWellFormed
  site := deletion.site.mapOfIso iso.incidenceIso
  firstReplacement := deletion.firstReplacement
  secondReplacement := deletion.secondReplacement
  replacements_ne := deletion.replacements_ne
  edgeMap edge := deletion.edgeMap (iso.incidenceIso.edgeEquiv.symm edge)
  edgeMap_first_lower := by simp [ODeletionSite.mapOfIso,
    OStrandAt.mapOfIso, deletion.edgeMap_first_lower]
  edgeMap_first_upper := by simp [ODeletionSite.mapOfIso,
    OStrandAt.mapOfIso, deletion.edgeMap_first_upper]
  edgeMap_second_lower := by simp [ODeletionSite.mapOfIso,
    OStrandAt.mapOfIso, deletion.edgeMap_second_lower]
  edgeMap_second_upper := by simp [ODeletionSite.mapOfIso,
    OStrandAt.mapOfIso, deletion.edgeMap_second_upper]
  edgeMap_surjective targetEdge := by
    rcases deletion.edgeMap_surjective targetEdge with ⟨sourceEdge, hsource⟩
    exact ⟨iso.incidenceIso.edgeEquiv sourceEdge, by simpa using hsource⟩
  edgeMap_eq_iff first second := by
    rw [deletion.edgeMap_eq_iff]
    simp only [iso.incidenceIso.edgeEquiv.symm.injective.eq_iff]
    simp [ODeletionSite.mapOfIso, OStrandAt.mapOfIso,
      OStrandAt.edges]
    simp_rw [Equiv.symm_apply_eq]
  atomEquiv :=
    (retainedAtomEquivOfSourceIso iso.incidenceIso deletion.site).symm.trans
      deletion.atomEquiv
  survivingEdgeEquiv :=
    (retainedEdgeEquivOfSourceIso iso.incidenceIso deletion.site).symm.trans
      deletion.survivingEdgeEquiv
  survivingEdgeEquiv_coe edge := by
    exact deletion.survivingEdgeEquiv_coe
      ((retainedEdgeEquivOfSourceIso iso.incidenceIso deletion.site).symm edge)
  portEquiv :=
    (retainedPortEquivOfSourceIso iso.incidenceIso deletion.site).symm.trans
      deletion.portEquiv
  lineEquiv := iso.incidenceIso.lineEquiv.symm.trans deletion.lineEquiv
  linkEquiv := iso.incidenceIso.linkEquiv.symm.trans deletion.linkEquiv
  atomKind_map atom := by
    let sourceAtom :=
      (retainedAtomEquivOfSourceIso iso.incidenceIso deletion.site).symm atom
    calc
      target.incidence.atomKind (deletion.atomEquiv sourceAtom) =
          source.incidence.atomKind sourceAtom.1 :=
        deletion.atomKind_map sourceAtom
      _ = renamed.incidence.atomKind atom.1 := by
        change source.incidence.atomKind
            (iso.incidenceIso.atomEquiv.symm atom.1) =
          renamed.incidence.atomKind atom.1
        have hmap := (iso.incidenceIso.atomKind_map
          (iso.incidenceIso.atomEquiv.symm atom.1)).symm
        rw [iso.incidenceIso.atomEquiv.apply_symm_apply] at hmap
        exact hmap
  survivingEdgeForm_map edge := by
    let sourceEdge :=
      (retainedEdgeEquivOfSourceIso iso.incidenceIso deletion.site).symm edge
    calc
      target.incidence.edgeForm (deletion.edgeMap sourceEdge.1) =
          source.incidence.edgeForm sourceEdge.1 :=
        deletion.survivingEdgeForm_map sourceEdge
      _ = renamed.incidence.edgeForm edge.1 := by
        change source.incidence.edgeForm
            (iso.incidenceIso.edgeEquiv.symm edge.1) =
          renamed.incidence.edgeForm edge.1
        have hmap := (iso.incidenceIso.edgeForm_map
          (iso.incidenceIso.edgeEquiv.symm edge.1)).symm
        rw [iso.incidenceIso.edgeEquiv.apply_symm_apply] at hmap
        exact hmap
  firstReplacementForm := by
    change OSpliceEdgeForms
      (renamed.incidence.edgeForm
        (iso.incidenceIso.edgeEquiv deletion.site.first.lower))
      (renamed.incidence.edgeForm
        (iso.incidenceIso.edgeEquiv deletion.site.first.upper))
      (target.incidence.edgeForm deletion.firstReplacement)
    rw [iso.incidenceIso.edgeForm_map, iso.incidenceIso.edgeForm_map]
    exact deletion.firstReplacementForm
  secondReplacementForm := by
    change OSpliceEdgeForms
      (renamed.incidence.edgeForm
        (iso.incidenceIso.edgeEquiv deletion.site.second.lower))
      (renamed.incidence.edgeForm
        (iso.incidenceIso.edgeEquiv deletion.site.second.upper))
      (target.incidence.edgeForm deletion.secondReplacement)
    rw [iso.incidenceIso.edgeForm_map, iso.incidenceIso.edgeForm_map]
    exact deletion.secondReplacementForm
  portAtom_map port := by
    let sourcePort :=
      (retainedPortEquivOfSourceIso iso.incidenceIso deletion.site).symm port
    change target.incidence.portAtom (deletion.portEquiv sourcePort) =
      deletion.atomEquiv
        ((retainedAtomEquivOfSourceIso iso.incidenceIso deletion.site).symm
          ⟨renamed.incidence.portAtom port.1, _⟩)
    rw [deletion.portAtom_map sourcePort]
    congr 1
    apply Subtype.ext
    change source.incidence.portAtom
        (iso.incidenceIso.portEquiv.symm port.1) =
      iso.incidenceIso.atomEquiv.symm
        (renamed.incidence.portAtom port.1)
    exact iso.incidenceIso.symm.portAtom_map port.1
  portSide_map port := by
    let sourcePort :=
      (retainedPortEquivOfSourceIso iso.incidenceIso deletion.site).symm port
    change target.incidence.portSide (deletion.portEquiv sourcePort) =
      renamed.incidence.portSide port.1
    rw [deletion.portSide_map sourcePort]
    change source.incidence.portSide
        (iso.incidenceIso.portEquiv.symm port.1) =
      renamed.incidence.portSide port.1
    exact iso.incidenceIso.symm.portSide_map port.1
  portEdge_map port := by
    let sourcePort :=
      (retainedPortEquivOfSourceIso iso.incidenceIso deletion.site).symm port
    change target.incidence.portEdge (deletion.portEquiv sourcePort) =
      deletion.edgeMap
        (iso.incidenceIso.edgeEquiv.symm
          (renamed.incidence.portEdge port.1))
    rw [deletion.portEdge_map sourcePort]
    congr 1
    change source.incidence.portEdge
        (iso.incidenceIso.portEquiv.symm port.1) =
      iso.incidenceIso.edgeEquiv.symm
        (renamed.incidence.portEdge port.1)
    exact iso.incidenceIso.symm.portEdge_map port.1
  lineOfEdge_map edge := by
    have hmap := deletion.lineOfEdge_map
      (iso.incidenceIso.edgeEquiv.symm edge)
    exact hmap.trans (congrArg deletion.lineEquiv
      (iso.incidenceIso.symm.lineOfEdge_map edge))
  bounds_eq := iso.bounds_eq.symm.trans deletion.bounds_eq
  atomLayer_map atom := by
    let sourceAtom :=
      (retainedAtomEquivOfSourceIso iso.incidenceIso deletion.site).symm atom
    apply Subtype.ext
    calc
      (target.layers.atomLayer (deletion.atomEquiv sourceAtom)).1 =
          (source.layers.atomLayer sourceAtom.1).1 := by
        have hmap := congrArg Subtype.val
          (deletion.atomLayer_map sourceAtom)
        simpa only [AtomLayer.val_cast] using hmap
      _ = (renamed.layers.atomLayer atom.1).1 := by
        change (source.layers.atomLayer
            (iso.incidenceIso.atomEquiv.symm atom.1)).1 =
          (renamed.layers.atomLayer atom.1).1
        exact iso.symm.atomLayer_map atom.1
      _ = (AtomLayer.cast
          (iso.bounds_eq.symm.trans deletion.bounds_eq)
          (renamed.layers.atomLayer atom.1)).1 :=
        (AtomLayer.val_cast _ _).symm
  startLayer_map line := by
    apply Subtype.ext
    calc
      (target.layers.startLayer
          (deletion.lineEquiv
            (iso.incidenceIso.lineEquiv.symm line))).1 =
          (source.layers.startLayer
            (iso.incidenceIso.lineEquiv.symm line)).1 := by
        have hmap := congrArg Subtype.val
          (deletion.startLayer_map
            (iso.incidenceIso.lineEquiv.symm line))
        simpa only [AtomLayer.val_cast] using hmap
      _ = (renamed.layers.startLayer line).1 :=
        iso.symm.startLayer_map line
      _ = (AtomLayer.cast
          (iso.bounds_eq.symm.trans deletion.bounds_eq)
          (renamed.layers.startLayer line)).1 :=
        (AtomLayer.val_cast _ _).symm
  finishLayer_map line := by
    apply FinishLayer.exactCode_injective
    calc
      FinishLayer.exactCode
          (target.layers.finishLayer
            (deletion.lineEquiv
              (iso.incidenceIso.lineEquiv.symm line))) =
          FinishLayer.exactCode
            (source.layers.finishLayer
              (iso.incidenceIso.lineEquiv.symm line)) := by
        have hmap := congrArg FinishLayer.exactCode
          (deletion.finishLayer_map
            (iso.incidenceIso.lineEquiv.symm line))
        simpa only [FinishLayer.exactCode_cast] using hmap
      _ = FinishLayer.exactCode (renamed.layers.finishLayer line) :=
        iso.symm.finishLayer_map line
      _ = FinishLayer.exactCode
          (FinishLayer.cast
            (iso.bounds_eq.symm.trans deletion.bounds_eq)
            (renamed.layers.finishLayer line)) :=
        (FinishLayer.exactCode_cast _ _).symm
  bottomEndEquiv := iso.incidenceIso.bottomEndEquiv.symm.trans
    deletion.bottomEndEquiv
  bottomEndEquiv_edge endEdge := by
    change
      (deletion.bottomEndEquiv
        (iso.incidenceIso.bottomEndEquiv.symm endEdge)).1 =
      deletion.edgeMap (iso.incidenceIso.edgeEquiv.symm endEdge.1)
    rw [deletion.bottomEndEquiv_edge]
    rfl
  topEndEquiv := iso.incidenceIso.topEndEquiv.symm.trans
    deletion.topEndEquiv
  topEndEquiv_edge endEdge := by
    change
      (deletion.topEndEquiv
        (iso.incidenceIso.topEndEquiv.symm endEdge)).1 =
      deletion.edgeMap (iso.incidenceIso.edgeEquiv.symm endEdge.1)
    rw [deletion.topEndEquiv_edge]
    rfl
  linkEnds_map link := by
    change target.links.linkEnds
        (deletion.linkEquiv (iso.incidenceIso.linkEquiv.symm link)) =
      Sym2.map
        (iso.incidenceIso.bottomEndEquiv.symm.trans
          deletion.bottomEndEquiv)
        (renamed.links.linkEnds link)
    rw [deletion.linkEnds_map]
    have hlink : iso.symm.incidenceIso.linkEquiv link =
        iso.incidenceIso.linkEquiv.symm link :=
      rfl
    have hend : iso.symm.incidenceIso.bottomEndEquiv =
        iso.incidenceIso.bottomEndEquiv.symm := by
      apply Equiv.ext
      intro endEdge
      rfl
    have hsource := iso.symm.linkEnds_map link
    rw [hlink, hend] at hsource
    rw [hsource]
    induction renamed.links.linkEnds link using Sym2.inductionOn with
    | _ first second => rfl
  sameMaximalOvSegment_iff first second := by
    rw [deletion.sameMaximalOvSegment_iff]
    exact (iso.incidenceIso.symm.sameMaximalOvSegment_map_iff _ _)

/-- The precomposed deletion line map is the inverse source renaming followed
by the original deletion line map. -/
@[simp]
theorem precomposeSourceIso_lineEquiv_apply
    {source renamed target : MoleculeData}
    (iso : MoleculeDataIso source renamed)
    (deletion : ODeletion source target)
    (line : renamed.incidence.Line) :
    (deletion.precomposeSourceIso iso).lineEquiv line =
      deletion.lineEquiv (iso.incidenceIso.lineEquiv.symm line) :=
  rfl

/-- Precomposition is line-coherent with the forward source isomorphism. -/
@[simp]
theorem precomposeSourceIso_lineEquiv_map
    {source renamed target : MoleculeData}
    (iso : MoleculeDataIso source renamed)
    (deletion : ODeletion source target)
    (line : source.incidence.Line) :
    (deletion.precomposeSourceIso iso).lineEquiv
        (iso.incidenceIso.lineEquiv line) =
      deletion.lineEquiv line := by
  rw [precomposeSourceIso_lineEquiv_apply,
    iso.incidenceIso.lineEquiv.symm_apply_apply]

end ODeletion

/-! ## Local line-coherent confluence and global normal form -/

/-- A line-coherent terminal completion of a local peak of certified
O-deletions from one literal source. -/
structure ODeletionLineCoherentTerminalDiamondWitness
    {source left right : MoleculeData}
    (first : ODeletion source left)
    (second : ODeletion source right) where
  leftNormal : MoleculeData
  rightNormal : MoleculeData
  leftCompletion : AllODeletion left leftNormal
  rightCompletion : AllODeletion right rightNormal
  targetIso : MoleculeDataIso leftNormal rightNormal
  lineEquiv_map : ∀ line : source.incidence.Line,
    targetIso.incidenceIso.lineEquiv
        (leftCompletion.lineEquiv (first.lineEquiv line)) =
      rightCompletion.lineEquiv (second.lineEquiv line)

/-- Every local peak of certified O-deletions can be completed to terminal
C-molecules with an exact comparison respecting the inherited particle-line
maps. -/
def ODeletionLineCoherentTerminalDiamondCriterion : Prop :=
  ∀ {source left right : MoleculeData}
    (first : ODeletion source left)
    (second : ODeletion source right),
    Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second)

/-- The line-coherent local criterion implies the earlier bare terminal
diamond criterion. -/
theorem oDeletionTerminalDiamondCriterion_of_lineCoherent
    (diamond : ODeletionLineCoherentTerminalDiamondCriterion) :
    ODeletionTerminalDiamondCriterion := by
  intro source left right first second
  rcases diamond first second with ⟨witness⟩
  exact ⟨witness.leftNormal, witness.rightNormal,
    ⟨witness.leftCompletion⟩, ⟨witness.rightCompletion⟩,
    ⟨witness.targetIso⟩⟩

/-- Local line-coherent terminal diamonds imply the exact global normal form
for complete all-O deletion paths from arbitrary isomorphic sources. -/
theorem allODeletionIsoNormalForm_of_lineCoherentTerminalDiamond
    (diamond : ODeletionLineCoherentTerminalDiamondCriterion)
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget) :
    Nonempty (AllODeletionIsoNormalFormWitness sourceIso first second) := by
  cases first with
  | done data wellFormed isCMolecule =>
      cases second with
      | done =>
          exact ⟨{
            targetIso := sourceIso
            lineEquiv_map := fun _ ↦ rfl
          }⟩
      | step deletion rest =>
          have secondIsCMolecule : secondSource.IsCMolecule :=
            sourceIso.incidenceIso.isCMolecule isCMolecule
          exact False.elim
            ((IsCMolecule.not_oDeletion secondIsCMolecule).false deletion)
  | step firstStep firstRest =>
      cases second with
      | done data wellFormed isCMolecule =>
          have firstIsCMolecule : firstSource.IsCMolecule :=
            sourceIso.incidenceIso.symm.isCMolecule isCMolecule
          exact False.elim
            ((IsCMolecule.not_oDeletion firstIsCMolecule).false firstStep)
      | step secondStep secondRest =>
          let transportedFirst := firstStep.precomposeSourceIso sourceIso
          rcases diamond transportedFirst secondStep with ⟨middle⟩
          rcases allODeletionIsoNormalForm_of_lineCoherentTerminalDiamond
              diamond (MoleculeDataIso.refl _) firstRest
                middle.leftCompletion with
            ⟨leftWitness⟩
          rcases allODeletionIsoNormalForm_of_lineCoherentTerminalDiamond
              diamond (MoleculeDataIso.refl _) middle.rightCompletion
                secondRest with
            ⟨rightWitness⟩
          exact ⟨{
            targetIso :=
              (leftWitness.targetIso.trans middle.targetIso).trans
                rightWitness.targetIso
            lineEquiv_map := fun line ↦ by
              have leftRefl :
                  (MoleculeDataIso.refl _).incidenceIso.lineEquiv
                      (firstStep.lineEquiv line) =
                    firstStep.lineEquiv line :=
                rfl
              have rightRefl :
                  (MoleculeDataIso.refl _).incidenceIso.lineEquiv
                      (secondStep.lineEquiv
                        (sourceIso.incidenceIso.lineEquiv line)) =
                    secondStep.lineEquiv
                      (sourceIso.incidenceIso.lineEquiv line) :=
                rfl
              change
                rightWitness.targetIso.incidenceIso.lineEquiv
                    (middle.targetIso.incidenceIso.lineEquiv
                      (leftWitness.targetIso.incidenceIso.lineEquiv
                        (firstRest.lineEquiv
                          (firstStep.lineEquiv line)))) =
                  secondRest.lineEquiv
                    (secondStep.lineEquiv
                      (sourceIso.incidenceIso.lineEquiv line))
              rw [leftWitness.lineEquiv_map (firstStep.lineEquiv line)]
              rw [leftRefl]
              have hmiddle := middle.lineEquiv_map
                (sourceIso.incidenceIso.lineEquiv line)
              dsimp [transportedFirst] at hmiddle
              rw [sourceIso.incidenceIso.lineEquiv.symm_apply_apply] at hmiddle
              change
                middle.targetIso.incidenceIso.lineEquiv
                    (middle.leftCompletion.lineEquiv
                      (firstStep.lineEquiv line)) =
                  middle.rightCompletion.lineEquiv
                    (secondStep.lineEquiv
                      (sourceIso.incidenceIso.lineEquiv line)) at hmiddle
              rw [hmiddle]
              rw [rightWitness.lineEquiv_map
                (secondStep.lineEquiv
                  (sourceIso.incidenceIso.lineEquiv line))]
              rw [rightRefl]
          }⟩
termination_by Fintype.card firstSource.incidence.OAtom
decreasing_by
  · exact firstStep.card_targetOAtom_lt_source
  · calc
      _ < Fintype.card secondSource.incidence.OAtom :=
        secondStep.card_targetOAtom_lt_source
      _ = Fintype.card firstSource.incidence.OAtom :=
        (Fintype.card_congr sourceIso.incidenceIso.oAtomEquiv).symm

/-- The local line-coherent terminal diamond is sufficient for the global
normal-form criterion consumed by the canonical Penrose chain. -/
theorem allODeletionIsoNormalFormCriterion_of_lineCoherentTerminalDiamond
    (diamond : ODeletionLineCoherentTerminalDiamondCriterion) :
    AllODeletionIsoNormalFormCriterion := by
  intro firstSource secondSource firstTarget secondTarget sourceIso first second
  exact allODeletionIsoNormalForm_of_lineCoherentTerminalDiamond
    diamond sourceIso first second

end

end Boltzmann.Molecule
