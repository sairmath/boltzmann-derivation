module

public import Boltzmann.Molecule.ODeletionInsideRestrictionCarriers

/-!
# An actual O-deletion inside a selected component restriction

The supplied deletion is restricted to a complete original component union
containing its site. The target is literally the canonical restriction to
the exact selected target union, not a separately normalized molecule.
All surgery fields are proved from the actual carrier maps: the same four
source identities merge into the same two replacements; surviving edges,
remote ports, layers, ends, internal links and maximal O-serial segments
commute exactly. The initial-link carrier retains BOTH ends in the union.

No additional surgery, confluence, prescribed-flow or oracle premise is
used. This is a one-step theorem, not a complete-deletion or flow square.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion.InsideRestriction

open Classical ComponentRestrictionConstruction

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)
    (hselected : source.AtomInMoleculeComponents components deletion.site.atom)

private theorem sourceEdge_eq_iff
    (first second : (Source deletion components).incidence.Edge) :
    ((sourceRestriction deletion components).edgeEquiv.symm first).1 =
        ((sourceRestriction deletion components).edgeEquiv.symm second).1 ↔ first = second :=
  ⟨fun heq => (sourceRestriction deletion components).edgeEquiv.symm.injective
    (Subtype.ext heq), fun heq => congrArg
      (fun edge => ((sourceRestriction deletion components).edgeEquiv.symm edge).1) heq⟩

private theorem sourceEdge_firstStrand_iff
    (edge : (Source deletion components).incidence.Edge) :
    ((sourceRestriction deletion components).edgeEquiv.symm edge).1 ∈
        deletion.site.first.edges ↔
      edge ∈ (site deletion components hselected).first.edges := by
  simp only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
  rw [← site_first_lower_source deletion components hselected,
    ← site_first_upper_source deletion components hselected]
  exact or_congr (sourceEdge_eq_iff deletion components _ _)
    (sourceEdge_eq_iff deletion components _ _)

private theorem sourceEdge_secondStrand_iff
    (edge : (Source deletion components).incidence.Edge) :
    ((sourceRestriction deletion components).edgeEquiv.symm edge).1 ∈
        deletion.site.second.edges ↔
      edge ∈ (site deletion components hselected).second.edges := by
  simp only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
  rw [← site_second_lower_source deletion components hselected,
    ← site_second_upper_source deletion components hselected]
  exact or_congr (sourceEdge_eq_iff deletion components _ _)
    (sourceEdge_eq_iff deletion components _ _)

private theorem localEdgeMap_eq_iff
    (first second : (Source deletion components).incidence.Edge) :
    edgeMap deletion components first = edgeMap deletion components second ↔
      first = second ∨
        (first ∈ (site deletion components hselected).first.edges ∧
          second ∈ (site deletion components hselected).first.edges) ∨
        (first ∈ (site deletion components hselected).second.edges ∧
          second ∈ (site deletion components hselected).second.edges) := by
  have hmap : edgeMap deletion components first = edgeMap deletion components second ↔
      deletion.edgeMap ((sourceRestriction deletion components).edgeEquiv.symm first).1 =
        deletion.edgeMap ((sourceRestriction deletion components).edgeEquiv.symm second).1 := by
    constructor
    · intro heq
      have hread := congrArg
        (fun edge => ((targetRestriction deletion components).edgeEquiv.symm edge).1) heq
      simpa only [edgeMap_source] using hread
    · intro heq
      apply (targetRestriction deletion components).edgeEquiv.symm.injective
      apply Subtype.ext
      simpa only [edgeMap_source] using heq
  rw [hmap, deletion.edgeMap_eq_iff]
  exact or_congr (sourceEdge_eq_iff deletion components first second)
    (or_congr
      (and_congr (sourceEdge_firstStrand_iff deletion components hselected first)
        (sourceEdge_firstStrand_iff deletion components hselected second))
      (and_congr (sourceEdge_secondStrand_iff deletion components hselected first)
        (sourceEdge_secondStrand_iff deletion components hselected second)))

private theorem source_edgeForm (edge : (Source deletion components).incidence.Edge) :
    (Source deletion components).incidence.edgeForm edge =
      source.incidence.edgeForm ((sourceRestriction deletion components).edgeEquiv.symm edge).1 := by
  simpa only [Equiv.apply_symm_apply] using
    (sourceRestriction deletion components).edgeForm_map
      ((sourceRestriction deletion components).edgeEquiv.symm edge)

private theorem target_edgeForm (edge : (Target deletion components).incidence.Edge) :
    (Target deletion components).incidence.edgeForm edge =
      target.incidence.edgeForm ((targetRestriction deletion components).edgeEquiv.symm edge).1 := by
  simpa only [Equiv.apply_symm_apply] using
    (targetRestriction deletion components).edgeForm_map
      ((targetRestriction deletion components).edgeEquiv.symm edge)

private theorem source_portEdge (port : (Source deletion components).incidence.Port) :
    ((sourceRestriction deletion components).edgeEquiv.symm
      ((Source deletion components).incidence.portEdge port)).1 =
      source.incidence.portEdge
        ((sourceRestriction deletion components).portEquiv.symm port).1 := by
  obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).portEquiv.surjective port
  simp only [(sourceRestriction deletion components).portEdge_map, Equiv.symm_apply_apply]; rfl

private theorem source_lineOfEdge (edge : (Source deletion components).incidence.Edge) :
    ((sourceRestriction deletion components).lineEquiv.symm
      ((Source deletion components).incidence.lineOfEdge edge)).1 =
      source.incidence.lineOfEdge
        ((sourceRestriction deletion components).edgeEquiv.symm edge).1 := by
  obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).edgeEquiv.surjective edge
  simp only [(sourceRestriction deletion components).lineOfEdge_map, Equiv.symm_apply_apply]; rfl

/-- The supplied surgery restricts to an ACTUAL local deletion between
the two canonical whole-union restrictions when its site is selected. -/
def deletionCertificate : ODeletion (Source deletion components) (Target deletion components) where
  sourceWellFormed := (sourceRestriction deletion components).targetWellFormed
  targetWellFormed := (targetRestriction deletion components).targetWellFormed
  site := site deletion components hselected
  firstReplacement := firstReplacement deletion components hselected
  secondReplacement := secondReplacement deletion components hselected
  replacements_ne := by
    intro heq
    apply deletion.replacements_ne
    have hread := congrArg
      (fun edge => ((targetRestriction deletion components).edgeEquiv.symm edge).1) heq
    simpa only [firstReplacement_source, secondReplacement_source] using hread
  edgeMap := edgeMap deletion components
  edgeMap_first_lower := by
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    rw [edgeMap_source, firstReplacement_source, site_first_lower_source]
    exact deletion.edgeMap_first_lower
  edgeMap_first_upper := by
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    rw [edgeMap_source, firstReplacement_source, site_first_upper_source]
    exact deletion.edgeMap_first_upper
  edgeMap_second_lower := by
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    rw [edgeMap_source, secondReplacement_source, site_second_lower_source]
    exact deletion.edgeMap_second_lower
  edgeMap_second_upper := by
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    rw [edgeMap_source, secondReplacement_source, site_second_upper_source]
    exact deletion.edgeMap_second_upper
  edgeMap_surjective := edgeMap_surjective deletion components
  edgeMap_eq_iff := localEdgeMap_eq_iff deletion components hselected
  atomEquiv := atomEquiv deletion components hselected
  survivingEdgeEquiv := survivingEdgeEquiv deletion components hselected
  survivingEdgeEquiv_coe := survivingEdgeEquiv_coe deletion components hselected
  portEquiv := portEquiv deletion components hselected
  lineEquiv := lineEquiv deletion components
  linkEquiv := linkEquiv deletion components
  atomKind_map atom := by
    change (Target deletion components).incidence.atomKind
      ((targetRestriction deletion components).atomEquiv
        (deletion.selectedRetainedAtomEquiv components
          (sourceRetainedAtomEquiv deletion components hselected atom))) = _
    rw [(targetRestriction deletion components).atomKind_map]
    have hsource := (sourceRestriction deletion components).atomKind_map
      ((sourceRestriction deletion components).atomEquiv.symm atom.1)
    rw [Equiv.apply_symm_apply] at hsource
    rw [hsource]
    exact deletion.atomKind_map (sourceRetainedAtomEquiv deletion components hselected atom).1
  survivingEdgeForm_map edge := by
    rw [target_edgeForm, source_edgeForm, edgeMap_source]
    exact deletion.survivingEdgeForm_map
      (sourceRetainedEdgeEquiv deletion components hselected edge).1
  firstReplacementForm := by
    rw [source_edgeForm, source_edgeForm, target_edgeForm,
      site_first_lower_source, site_first_upper_source, firstReplacement_source]
    exact deletion.firstReplacementForm
  secondReplacementForm := by
    rw [source_edgeForm, source_edgeForm, target_edgeForm,
      site_second_lower_source, site_second_upper_source, secondReplacement_source]
    exact deletion.secondReplacementForm
  portAtom_map port := by
    change (Target deletion components).incidence.portAtom
      ((targetRestriction deletion components).portEquiv
        (deletion.selectedRetainedPortEquiv components
          (sourceRetainedPortEquiv deletion components hselected port))) = _
    rw [(targetRestriction deletion components).portAtom_map]
    apply (targetRestriction deletion components).atomEquiv.symm.injective
    apply Subtype.ext
    simp only [atomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    change target.incidence.portAtom
        (deletion.portEquiv (sourceRetainedPortEquiv deletion components hselected port).1) =
      deletion.atomEquiv
        (sourceRetainedAtomEquiv deletion components hselected
          ⟨(Source deletion components).incidence.portAtom port.1, port.2⟩).1
    rw [deletion.portAtom_map]
    apply congrArg deletion.atomEquiv
    apply Subtype.ext
    exact (portAtom_source deletion components port.1).symm
  portSide_map port := by
    change (Target deletion components).incidence.portSide
      ((targetRestriction deletion components).portEquiv
        (deletion.selectedRetainedPortEquiv components
          (sourceRetainedPortEquiv deletion components hselected port))) = _
    rw [(targetRestriction deletion components).portSide_map]
    have hsource := (sourceRestriction deletion components).portSide_map
      ((sourceRestriction deletion components).portEquiv.symm port.1)
    rw [Equiv.apply_symm_apply] at hsource
    rw [hsource]
    exact deletion.portSide_map (sourceRetainedPortEquiv deletion components hselected port).1
  portEdge_map port := by
    change (Target deletion components).incidence.portEdge
      ((targetRestriction deletion components).portEquiv
        (deletion.selectedRetainedPortEquiv components
          (sourceRetainedPortEquiv deletion components hselected port))) = _
    rw [(targetRestriction deletion components).portEdge_map]
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, edgeMap_source]
    change target.incidence.portEdge
        (deletion.portEquiv (sourceRetainedPortEquiv deletion components hselected port).1) =
      deletion.edgeMap ((sourceRestriction deletion components).edgeEquiv.symm
        ((Source deletion components).incidence.portEdge port.1)).1
    rw [deletion.portEdge_map, source_portEdge]
    rfl
  lineOfEdge_map edge := by
    change (Target deletion components).incidence.lineOfEdge
      ((targetRestriction deletion components).edgeEquiv
        (deletion.selectedEdgeMap components
          ((sourceRestriction deletion components).edgeEquiv.symm edge))) = _
    rw [(targetRestriction deletion components).lineOfEdge_map]
    apply (targetRestriction deletion components).lineEquiv.symm.injective
    apply Subtype.ext
    simp only [lineEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    change target.incidence.lineOfEdge
        (deletion.edgeMap ((sourceRestriction deletion components).edgeEquiv.symm edge).1) =
      deletion.lineEquiv ((sourceRestriction deletion components).lineEquiv.symm
        ((Source deletion components).incidence.lineOfEdge edge)).1
    rw [deletion.lineOfEdge_map, source_lineOfEdge]
  bounds_eq := (sourceRestriction deletion components).bounds_eq.symm.trans
    (deletion.bounds_eq.trans (targetRestriction deletion components).bounds_eq)
  atomLayer_map atom := by
    apply Subtype.ext
    change ((Target deletion components).layers.atomLayer
      ((targetRestriction deletion components).atomEquiv
        (deletion.selectedRetainedAtomEquiv components
          (sourceRetainedAtomEquiv deletion components hselected atom)))).1 = _
    rw [(targetRestriction deletion components).atomLayer_map]
    simp only [AtomLayer.val_cast]
    have hsource := congrArg Subtype.val
      ((sourceRestriction deletion components).atomLayer_map
        ((sourceRestriction deletion components).atomEquiv.symm atom.1))
    rw [Equiv.apply_symm_apply] at hsource
    simp only [AtomLayer.val_cast] at hsource
    have hmap := congrArg Subtype.val
      (deletion.atomLayer_map (sourceRetainedAtomEquiv deletion components hselected atom).1)
    simp only [AtomLayer.val_cast] at hmap
    exact hmap.trans hsource.symm
  startLayer_map line := by
    apply Subtype.ext
    change ((Target deletion components).layers.startLayer
      ((targetRestriction deletion components).lineEquiv
        (deletion.selectedLineEquiv components
          ((sourceRestriction deletion components).lineEquiv.symm line)))).1 = _
    rw [(targetRestriction deletion components).startLayer_map]
    simp only [AtomLayer.val_cast]
    have hsource := congrArg Subtype.val
      ((sourceRestriction deletion components).startLayer_map
        ((sourceRestriction deletion components).lineEquiv.symm line))
    rw [Equiv.apply_symm_apply] at hsource
    simp only [AtomLayer.val_cast] at hsource
    have hmap := congrArg Subtype.val (deletion.startLayer_map
      ((sourceRestriction deletion components).lineEquiv.symm line).1)
    simp only [AtomLayer.val_cast] at hmap
    exact hmap.trans hsource.symm
  finishLayer_map line := by
    apply FinishLayer.exactCode_injective
    change FinishLayer.exactCode ((Target deletion components).layers.finishLayer
      ((targetRestriction deletion components).lineEquiv
        (deletion.selectedLineEquiv components
          ((sourceRestriction deletion components).lineEquiv.symm line)))) = _
    rw [(targetRestriction deletion components).finishLayer_map]
    simp only [FinishLayer.exactCode_cast]
    have hsource := congrArg FinishLayer.exactCode
      ((sourceRestriction deletion components).finishLayer_map
        ((sourceRestriction deletion components).lineEquiv.symm line))
    rw [Equiv.apply_symm_apply] at hsource
    simp only [FinishLayer.exactCode_cast] at hsource
    have hmap := congrArg FinishLayer.exactCode (deletion.finishLayer_map
      ((sourceRestriction deletion components).lineEquiv.symm line).1)
    simp only [FinishLayer.exactCode_cast] at hmap
    exact hmap.trans hsource.symm
  bottomEndEquiv := bottomEndEquiv deletion components
  bottomEndEquiv_edge endEdge := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).bottomEndEquiv.surjective endEdge
    simp only [bottomEndEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).bottomEndEquiv_edge,
      (sourceRestriction deletion components).bottomEndEquiv_edge]
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, edgeMap_source]
    exact deletion.bottomEndEquiv_edge retained.1
  topEndEquiv := topEndEquiv deletion components
  topEndEquiv_edge endEdge := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).topEndEquiv.surjective endEdge
    simp only [topEndEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).topEndEquiv_edge,
      (sourceRestriction deletion components).topEndEquiv_edge]
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, edgeMap_source]
    exact deletion.topEndEquiv_edge retained.1
  linkEnds_map link := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).linkEquiv.surjective link
    simp only [linkEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).linkEnds_map,
      deletion.selectedLinkEquiv_linkEnds, (sourceRestriction deletion components).linkEnds_map,
      Sym2.map_map, Sym2.map_map]
    apply Sym2.map_congr
    intro endEdge _
    simp only [Function.comp_apply, bottomEndEquiv, Equiv.trans_apply,
      Equiv.symm_apply_apply]
  sameMaximalOvSegment_iff first second := by
    let firstSource := (sourceRestriction deletion components).edgeEquiv.symm first
    let secondSource := (sourceRestriction deletion components).edgeEquiv.symm second
    constructor
    · intro htarget
      have hglobalTarget := (targetRestriction deletion components).sameMaximalOvSegment_reflect htarget
      have hglobalSource : source.incidence.SameMaximalOvSegment firstSource.1 secondSource.1 := by
        apply (deletion.sameMaximalOvSegment_iff firstSource.1 secondSource.1).mp
        simpa only [edgeMap_source] using hglobalTarget
      have hlocal := (sourceRestriction deletion components).sameMaximalOvSegment_map
        firstSource.2 secondSource.2 hglobalSource
      change (Source deletion components).incidence.SameMaximalOvSegment
        ((sourceRestriction deletion components).edgeEquiv firstSource)
        ((sourceRestriction deletion components).edgeEquiv secondSource) at hlocal
      simpa only [firstSource, secondSource, Equiv.apply_symm_apply] using hlocal
    · intro hsource
      have hglobalSource := (sourceRestriction deletion components).sameMaximalOvSegment_reflect hsource
      have hglobalTarget := (deletion.sameMaximalOvSegment_iff firstSource.1 secondSource.1).mpr
        hglobalSource
      exact (targetRestriction deletion components).sameMaximalOvSegment_map
        (deletion.selectedEdgeMap components firstSource).2
        (deletion.selectedEdgeMap components secondSource).2 hglobalTarget

/-- Exact source-site identity of the constructed local deletion. -/
@[simp] theorem deletionCertificate_site :
    (deletionCertificate deletion components hselected).site = site deletion components hselected :=
  rfl

/-- The local deletion has the original edge map as its literal ambient reader. -/
theorem deletionCertificate_edge_source
    (edge : (Source deletion components).incidence.Edge) :
    ((targetRestriction deletion components).edgeEquiv.symm
      ((deletionCertificate deletion components hselected).edgeMap edge)).1 =
      deletion.edgeMap ((sourceRestriction deletion components).edgeEquiv.symm edge).1 :=
  edgeMap_source deletion components edge

/-- The local deletion has the original line equivalence as its literal
ambient reader, on every local line including atom-free lines. -/
theorem deletionCertificate_line_source
    (line : (Source deletion components).incidence.Line) :
    ((targetRestriction deletion components).lineEquiv.symm
      ((deletionCertificate deletion components hselected).lineEquiv line)).1 =
      deletion.lineEquiv ((sourceRestriction deletion components).lineEquiv.symm line).1 := by
  simp only [deletionCertificate, lineEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

end

end Boltzmann.Molecule.ODeletion.InsideRestriction
