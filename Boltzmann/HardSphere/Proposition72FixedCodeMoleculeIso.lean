module

public import Boltzmann.HardSphere.Proposition72FixedCodeCoordinates
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism

/-!
# Full single-layer molecule recovery from common code coordinates

In a fixed actual incidence-code fiber, equality of the root subset and
initial-link pair set recovers every stored molecule field for singleton
physical bounds. The primitive maps and the full line map pass through
the same fixed incidence representative. Initial-link identities are
recovered from their exact unordered pairs, not from a count or an assumed
isomorphism. The bounds remain explicit absolute physical bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition72PresentationOfCode

open Classical Boltzmann.Molecule
noncomputable section

variable {code : Proposition72RealizedIncidenceCode}
variable (source target : Proposition72PresentationOfCode code)

/-- The original line map obtained by equality of common coordinates. -/
def lineMap : source.1.molecule.data.incidence.Line ≃ target.1.molecule.data.incidence.Line :=
  source.lines.trans target.lines.symm

/-- Equality of the pair-set code recovers every original link identity. -/
def linkMap (sameLinks : source.links = target.links) :
    source.1.molecule.data.incidence.Link ≃ target.1.molecule.data.incidence.Link :=
  source.linkCoordinates.trans
    ((Equiv.subtypeEquivRight (fun pair => show pair ∈ source.links ↔ pair ∈ target.links by
      rw [sameLinks])).trans target.linkCoordinates.symm)

/-- Each recovered link has the same complete common-coordinate pair. -/
theorem linkMap_pair (sameLinks : source.links = target.links)
    (link : source.1.molecule.data.incidence.Link) :
    target.linkPair (linkMap source target sameLinks link) = source.linkPair link := by
  exact congrArg Subtype.val (target.linkCoordinates.apply_symm_apply
    ((Equiv.subtypeEquivRight (fun pair => show pair ∈ source.links ↔ pair ∈ target.links by
      rw [sameLinks])) (source.linkCoordinates link)))

/-- All five complete original carriers and all raw stored fields are
recovered from incidence code equality and the actual link-pair set. -/
def rawIso (sameLinks : source.links = target.links) :
    RawIncidenceIso source.1.molecule.data.incidence target.1.molecule.data.incidence where
  atomEquiv := source.primitive.atomEquiv.trans target.primitive.atomEquiv.symm
  edgeEquiv := source.primitive.edgeEquiv.trans target.primitive.edgeEquiv.symm
  portEquiv := source.primitive.portEquiv.trans target.primitive.portEquiv.symm
  lineEquiv := lineMap source target
  linkEquiv := linkMap source target sameLinks
  atomKind_map atom := by
    rw [← target.primitive_kind]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, source.primitive_kind]
  edgeForm_map edge := by
    rw [← target.primitive_form]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, source.primitive_form]
  portEdge_map port := by
    apply target.primitive.edgeEquiv.injective
    rw [← target.primitive.portEdge_map]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, source.primitive.portEdge_map]
  portAtom_map port := by
    apply target.primitive.atomEquiv.injective
    rw [← target.primitive.portAtom_map]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, source.primitive.portAtom_map]
  portSide_map port := by
    simp only [Equiv.trans_apply]
    rw [← target.primitive.portSide_map
      (target.primitive.portEquiv.symm (source.primitive.portEquiv port))]
    simp only [Equiv.apply_symm_apply, source.primitive.portSide_map]
  lineOfEdge_map edge := by
    apply target.lines.injective
    rw [target.lines_owner]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, lineMap, source.lines_owner]

/-- Complete unordered initial-line pairs commute with the recovered maps. -/
theorem rawIso_linkLines (sameLinks : source.links = target.links)
    (link : source.1.molecule.data.incidence.Link) :
    target.1.molecule.data.links.linkLines target.1.molecule.wellFormed.lineEndWellFormed
        ((rawIso source target sameLinks).linkEquiv link) =
      Sym2.map (rawIso source target sameLinks).lineEquiv
        (source.1.molecule.data.links.linkLines source.1.molecule.wellFormed.lineEndWellFormed link) := by
  apply Sym2.map.injective target.lines.injective
  rw [Sym2.map_map]
  have compose : (fun line => target.lines ((rawIso source target sameLinks).lineEquiv line)) =
      source.lines := by
    funext line
    exact target.lines.apply_symm_apply (source.lines line)
  change target.linkPair (linkMap source target sameLinks link) = _
  rw [linkMap_pair]
  change Sym2.map source.lines _ = Sym2.map
    (target.lines ∘ (rawIso source target sameLinks).lineEquiv) _
  rw [show target.lines ∘ (rawIso source target sameLinks).lineEquiv = source.lines from compose]

private theorem rootCoordinate_iff (presentation : Proposition72PresentationOfCode code)
    (line : presentation.1.molecule.data.incidence.Line) :
    presentation.lines line ∈ presentation.roots ↔
      presentation.1.molecule.data.layers.IsRootLine line := by
  simp only [roots, Finset.mem_image, presentation.lines.injective.eq_iff,
    exists_eq_right, LayerData.mem_rootLines]

/-- Equality of the actual root-subset coordinate preserves precisely the
root-sentinel status of every recovered original line. -/
theorem lineMap_root_iff (sameRoots : source.roots = target.roots)
    (line : source.1.molecule.data.incidence.Line) :
    target.1.molecule.data.layers.IsRootLine (lineMap source target line) ↔
      source.1.molecule.data.layers.IsRootLine line := by
  rw [← rootCoordinate_iff, ← rootCoordinate_iff, lineMap, Equiv.trans_apply,
    Equiv.apply_symm_apply, ← sameRoots]

/-- Every stored single-layer molecule field follows from the actual code,
root marks, link pairs and the same singleton physical bounds. -/
def moleculeIso (sameLinks : source.links = target.links)
    (sameRoots : source.roots = target.roots)
    (sameBounds : source.1.molecule.data.layers.bounds = target.1.molecule.data.layers.bounds)
    (singleton : source.1.molecule.data.layers.bounds.ellLo =
      source.1.molecule.data.layers.bounds.ellHi) :
    MoleculeDataIso source.1.molecule.data target.1.molecule.data where
  incidenceIso := rawIso source target sameLinks
  bounds_eq := sameBounds
  atomLayer_map atom := by
    have firstLo := AtomLayer.lower_le (source.1.molecule.data.layers.atomLayer atom)
    have firstHi := AtomLayer.le_upper (source.1.molecule.data.layers.atomLayer atom)
    have secondLo := AtomLayer.lower_le
      (target.1.molecule.data.layers.atomLayer ((rawIso source target sameLinks).atomEquiv atom))
    have secondHi := AtomLayer.le_upper
      (target.1.molecule.data.layers.atomLayer ((rawIso source target sameLinks).atomEquiv atom))
    have sameLo := congrArg LayerBounds.ellLo sameBounds
    have sameHi := congrArg LayerBounds.ellHi sameBounds
    omega
  startLayer_map line := by
    have firstLo := AtomLayer.lower_le (source.1.molecule.data.layers.startLayer line)
    have firstHi := AtomLayer.le_upper (source.1.molecule.data.layers.startLayer line)
    have secondLo := AtomLayer.lower_le
      (target.1.molecule.data.layers.startLayer ((rawIso source target sameLinks).lineEquiv line))
    have secondHi := AtomLayer.le_upper
      (target.1.molecule.data.layers.startLayer ((rawIso source target sameLinks).lineEquiv line))
    have sameLo := congrArg LayerBounds.ellLo sameBounds
    have sameHi := congrArg LayerBounds.ellHi sameBounds
    omega
  finishLayer_map line := by
    have roots := lineMap_root_iff source target sameRoots line
    change target.1.molecule.data.layers.IsRootLine
      ((rawIso source target sameLinks).lineEquiv line) ↔ _ at roots
    unfold LayerData.IsRootLine at roots
    cases first : source.1.molecule.data.layers.finishLayer line with
    | rootSentinel =>
      have second := roots.mpr first
      rw [second]
      rfl
    | physical firstLayer =>
      cases second : target.1.molecule.data.layers.finishLayer
          ((rawIso source target sameLinks).lineEquiv line) with
      | rootSentinel =>
        have impossible := roots.mp second
        rw [first] at impossible
        cases impossible
      | physical secondLayer =>
        simp only [FinishLayer.exactCode]
        congr 1
        have firstLo := firstLayer.lower_le
        have firstHi := firstLayer.le_upper
        have secondLo := secondLayer.lower_le
        have secondHi := secondLayer.le_upper
        have sameLo := congrArg LayerBounds.ellLo sameBounds
        have sameHi := congrArg LayerBounds.ellHi sameBounds
        omega
  linkEnds_map link :=
    ((rawIso source target sameLinks).linkEnds_map_iff_linkLines_map
      source.1.molecule.data.links target.1.molecule.data.links
      source.1.molecule.wellFormed.lineEndWellFormed
      target.1.molecule.wellFormed.lineEndWellFormed link).mpr
        (rawIso_linkLines source target sameLinks link)

end
end Boltzmann.HardSphere.Proposition72PresentationOfCode
