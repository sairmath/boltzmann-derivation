module

public import Boltzmann.Molecule.ODeletionLineCoherentNormalForm

/-!
# Exact uniqueness of one O-deletion target at a fixed O-atom

Two certified Definition 3.10 deletions at the same O-atom can choose
different concrete target carriers and can list the two local strands in
opposite orders. This file proves that the targets are nevertheless exactly
isomorphic as stored molecule data. The isomorphism commutes with the edge
quotient, particle-line, link, and end-edge maps.

This settles the same-atom critical pair. It does not assert that an
arbitrary target admits a complete deletion sequence, nor does it settle
critical pairs at distinct, possibly overlapping sites.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

private noncomputable def quotientEquivOfSurjectiveMapsWithSameKernel
    {source firstTarget secondTarget : Type}
    (first : source → firstTarget) (second : source → secondTarget)
    (first_surjective : Function.Surjective first)
    (second_surjective : Function.Surjective second)
    (same_kernel : ∀ left right,
      first left = first right ↔ second left = second right) :
    firstTarget ≃ secondTarget := by
  classical
  let preimage : firstTarget → source := fun target ↦
    Classical.choose (first_surjective target)
  have preimage_spec : ∀ target, first (preimage target) = target :=
    fun target ↦ Classical.choose_spec (first_surjective target)
  refine Equiv.ofBijective (fun target ↦ second (preimage target)) ⟨?_, ?_⟩
  · intro left right equality
    have sourceEquality :
        first (preimage left) = first (preimage right) :=
      (same_kernel (preimage left) (preimage right)).mpr equality
    simpa only [preimage_spec] using sourceEquality
  · intro target
    rcases second_surjective target with ⟨sourceValue, rfl⟩
    refine ⟨first sourceValue, ?_⟩
    exact (same_kernel (preimage (first sourceValue)) sourceValue).mp
      ((preimage_spec (first sourceValue)))

private theorem quotientEquivOfSurjectiveMapsWithSameKernel_map
    {source firstTarget secondTarget : Type}
    (first : source → firstTarget) (second : source → secondTarget)
    (first_surjective : Function.Surjective first)
    (second_surjective : Function.Surjective second)
    (same_kernel : ∀ left right,
      first left = first right ↔ second left = second right)
    (value : source) :
    quotientEquivOfSurjectiveMapsWithSameKernel first second
        first_surjective second_surjective same_kernel (first value) =
      second value := by
  classical
  change second (Classical.choose (first_surjective (first value))) =
    second value
  exact (same_kernel
    (Classical.choose (first_surjective (first value))) value).mp
      (Classical.choose_spec (first_surjective (first value)))

/-- Splicing a fixed ordered pair of edge forms has a unique result form. -/
theorem OSpliceEdgeForms.result_unique
    {first second firstResult secondResult : EdgeForm}
    (left : OSpliceEdgeForms first second firstResult)
    (right : OSpliceEdgeForms first second secondResult) :
    firstResult = secondResult := by
  cases left <;> cases right <;> rfl

/-- Two deletions at the same oriented site assign the same form to the
images of every source edge. -/
theorem ODeletion.edgeForm_edgeMap_eq_of_site_eq
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (edge : source.incidence.Edge) :
    secondTarget.incidence.edgeForm (second.edgeMap edge) =
      firstTarget.incidence.edgeForm (first.edgeMap edge) := by
  by_cases removed : edge ∈ first.site.removedEdges
  · rw [ODeletionSite.mem_removedEdges_iff] at removed
    rcases removed with h | h | h | h
    · have hsecond : edge = second.site.first.lower :=
        h.trans (congrArg (fun site ↦ site.first.lower) site_eq)
      calc
        secondTarget.incidence.edgeForm (second.edgeMap edge) =
            secondTarget.incidence.edgeForm second.firstReplacement := by
          rw [hsecond, second.edgeMap_first_lower]
        _ = firstTarget.incidence.edgeForm first.firstReplacement :=
          second.firstReplacementForm.result_unique
            (site_eq ▸ first.firstReplacementForm)
        _ = firstTarget.incidence.edgeForm (first.edgeMap edge) := by
          rw [h, first.edgeMap_first_lower]
    · have hsecond : edge = second.site.first.upper :=
        h.trans (congrArg (fun site ↦ site.first.upper) site_eq)
      calc
        secondTarget.incidence.edgeForm (second.edgeMap edge) =
            secondTarget.incidence.edgeForm second.firstReplacement := by
          rw [hsecond, second.edgeMap_first_upper]
        _ = firstTarget.incidence.edgeForm first.firstReplacement :=
          second.firstReplacementForm.result_unique
            (site_eq ▸ first.firstReplacementForm)
        _ = firstTarget.incidence.edgeForm (first.edgeMap edge) := by
          rw [h, first.edgeMap_first_upper]
    · have hsecond : edge = second.site.second.lower :=
        h.trans (congrArg (fun site ↦ site.second.lower) site_eq)
      calc
        secondTarget.incidence.edgeForm (second.edgeMap edge) =
            secondTarget.incidence.edgeForm second.secondReplacement := by
          rw [hsecond, second.edgeMap_second_lower]
        _ = firstTarget.incidence.edgeForm first.secondReplacement :=
          second.secondReplacementForm.result_unique
            (site_eq ▸ first.secondReplacementForm)
        _ = firstTarget.incidence.edgeForm (first.edgeMap edge) := by
          rw [h, first.edgeMap_second_lower]
    · have hsecond : edge = second.site.second.upper :=
        h.trans (congrArg (fun site ↦ site.second.upper) site_eq)
      calc
        secondTarget.incidence.edgeForm (second.edgeMap edge) =
            secondTarget.incidence.edgeForm second.secondReplacement := by
          rw [hsecond, second.edgeMap_second_upper]
        _ = firstTarget.incidence.edgeForm first.secondReplacement :=
          second.secondReplacementForm.result_unique
            (site_eq ▸ first.secondReplacementForm)
        _ = firstTarget.incidence.edgeForm (first.edgeMap edge) := by
          rw [h, first.edgeMap_second_upper]
  · let firstRetained : RetainedODeletionEdge first.site := ⟨edge, removed⟩
    have secondNotRemoved : edge ∉ second.site.removedEdges := by
      simpa only [site_eq] using removed
    let secondRetained : RetainedODeletionEdge second.site :=
      ⟨edge, secondNotRemoved⟩
    exact (second.survivingEdgeForm_map secondRetained).trans
      (first.survivingEdgeForm_map firstRetained).symm

private def ODeletion.targetAtomEquivOfSiteEq
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site) :
    firstTarget.incidence.Atom ≃ secondTarget.incidence.Atom := by
  exact first.atomEquiv.symm |>.trans
    (Equiv.cast (congrArg RetainedODeletionAtom site_eq) |>.trans
      second.atomEquiv)

private theorem retainedODeletionAtom_cast_val
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    (site_eq : firstSite = secondSite)
    (atom : RetainedODeletionAtom firstSite) :
    ((Equiv.cast (congrArg RetainedODeletionAtom site_eq)) atom).1 = atom.1 := by
  subst secondSite
  rfl

private def ODeletion.targetPortEquivOfSiteEq
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site) :
    firstTarget.incidence.Port ≃ secondTarget.incidence.Port := by
  exact first.portEquiv.symm |>.trans
    (Equiv.cast (congrArg RetainedODeletionPort site_eq) |>.trans
      second.portEquiv)

private theorem retainedODeletionPort_cast_val
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    (site_eq : firstSite = secondSite)
    (port : RetainedODeletionPort firstSite) :
    ((Equiv.cast (congrArg RetainedODeletionPort site_eq)) port).1 = port.1 := by
  subst secondSite
  rfl

private def ODeletion.targetLineEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget) :
    firstTarget.incidence.Line ≃ secondTarget.incidence.Line :=
  first.lineEquiv.symm.trans second.lineEquiv

private def ODeletion.targetLinkEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget) :
    firstTarget.incidence.Link ≃ secondTarget.incidence.Link :=
  first.linkEquiv.symm.trans second.linkEquiv

private def ODeletion.targetEdgeEquivOfSiteEq
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site) :
    firstTarget.incidence.Edge ≃ secondTarget.incidence.Edge :=
  quotientEquivOfSurjectiveMapsWithSameKernel
    first.edgeMap second.edgeMap
    first.edgeMap_surjective second.edgeMap_surjective
    (fun left right ↦ by
      rw [first.edgeMap_eq_iff, second.edgeMap_eq_iff]
      rw [congrArg (fun site ↦ site.first.edges) site_eq,
        congrArg (fun site ↦ site.second.edges) site_eq])

private theorem ODeletion.targetEdgeEquivOfSiteEq_edgeMap
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (edge : source.incidence.Edge) :
    first.targetEdgeEquivOfSiteEq second site_eq (first.edgeMap edge) =
      second.edgeMap edge := by
  exact quotientEquivOfSurjectiveMapsWithSameKernel_map
    first.edgeMap second.edgeMap
    first.edgeMap_surjective second.edgeMap_surjective
    (fun left right ↦ by
      rw [first.edgeMap_eq_iff, second.edgeMap_eq_iff]
      rw [congrArg (fun site ↦ site.first.edges) site_eq,
        congrArg (fun site ↦ site.second.edges) site_eq]) edge

@[simp]
private theorem ODeletion.targetAtomEquivOfSiteEq_atomEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (atom : RetainedODeletionAtom first.site) :
    first.targetAtomEquivOfSiteEq second site_eq (first.atomEquiv atom) =
      second.atomEquiv
        ((Equiv.cast (congrArg RetainedODeletionAtom site_eq)) atom) := by
  simp [ODeletion.targetAtomEquivOfSiteEq]

@[simp]
private theorem ODeletion.targetPortEquivOfSiteEq_portEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (port : RetainedODeletionPort first.site) :
    first.targetPortEquivOfSiteEq second site_eq (first.portEquiv port) =
      second.portEquiv
        ((Equiv.cast (congrArg RetainedODeletionPort site_eq)) port) := by
  simp [ODeletion.targetPortEquivOfSiteEq]

@[simp]
private theorem ODeletion.targetLineEquiv_lineEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (line : source.incidence.Line) :
    first.targetLineEquiv second (first.lineEquiv line) =
      second.lineEquiv line := by
  simp [ODeletion.targetLineEquiv]

@[simp]
private theorem ODeletion.targetLinkEquiv_linkEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (link : source.incidence.Link) :
    first.targetLinkEquiv second (first.linkEquiv link) =
      second.linkEquiv link := by
  simp [ODeletion.targetLinkEquiv]

private noncomputable def ODeletion.sameSiteTargetIncidenceIso
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site) :
    RawIncidenceIso firstTarget.incidence secondTarget.incidence where
  atomEquiv := first.targetAtomEquivOfSiteEq second site_eq
  edgeEquiv := first.targetEdgeEquivOfSiteEq second site_eq
  portEquiv := first.targetPortEquivOfSiteEq second site_eq
  lineEquiv := first.targetLineEquiv second
  linkEquiv := first.targetLinkEquiv second
  atomKind_map atom := by
    rcases first.atomEquiv.surjective atom with ⟨sourceAtom, rfl⟩
    rw [first.targetAtomEquivOfSiteEq_atomEquiv]
    rw [second.atomKind_map, first.atomKind_map]
    exact congrArg source.incidence.atomKind
      (retainedODeletionAtom_cast_val site_eq sourceAtom)
  edgeForm_map edge := by
    rcases first.edgeMap_surjective edge with ⟨sourceEdge, rfl⟩
    rw [first.targetEdgeEquivOfSiteEq_edgeMap]
    exact first.edgeForm_edgeMap_eq_of_site_eq second site_eq sourceEdge
  portEdge_map port := by
    rcases first.portEquiv.surjective port with ⟨sourcePort, rfl⟩
    rw [first.targetPortEquivOfSiteEq_portEquiv]
    rw [second.portEdge_map, first.portEdge_map,
      first.targetEdgeEquivOfSiteEq_edgeMap]
    exact congrArg second.edgeMap
      (congrArg source.incidence.portEdge
        (retainedODeletionPort_cast_val site_eq sourcePort))
  portAtom_map port := by
    rcases first.portEquiv.surjective port with ⟨sourcePort, rfl⟩
    rw [first.targetPortEquivOfSiteEq_portEquiv]
    rw [second.portAtom_map, first.portAtom_map,
      first.targetAtomEquivOfSiteEq_atomEquiv]
    apply congrArg second.atomEquiv
    apply Subtype.ext
    exact (congrArg source.incidence.portAtom
      (retainedODeletionPort_cast_val site_eq sourcePort)).trans
        (retainedODeletionAtom_cast_val site_eq
          ⟨source.incidence.portAtom sourcePort.1, sourcePort.2⟩).symm
  portSide_map port := by
    rcases first.portEquiv.surjective port with ⟨sourcePort, rfl⟩
    rw [first.targetPortEquivOfSiteEq_portEquiv]
    rw [second.portSide_map, first.portSide_map]
    exact congrArg source.incidence.portSide
      (retainedODeletionPort_cast_val site_eq sourcePort)
  lineOfEdge_map edge := by
    rcases first.edgeMap_surjective edge with ⟨sourceEdge, rfl⟩
    rw [first.targetEdgeEquivOfSiteEq_edgeMap]
    rw [second.lineOfEdge_map, first.lineOfEdge_map,
      first.targetLineEquiv_lineEquiv]

@[simp]
private theorem ODeletion.sameSiteTargetIncidenceIso_atomEquiv_atomEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (atom : RetainedODeletionAtom first.site) :
    (first.sameSiteTargetIncidenceIso second site_eq).atomEquiv
        (first.atomEquiv atom) =
      second.atomEquiv
        ((Equiv.cast (congrArg RetainedODeletionAtom site_eq)) atom) :=
  first.targetAtomEquivOfSiteEq_atomEquiv second site_eq atom

@[simp]
private theorem ODeletion.sameSiteTargetIncidenceIso_edgeEquiv_edgeMap
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (edge : source.incidence.Edge) :
    (first.sameSiteTargetIncidenceIso second site_eq).edgeEquiv
        (first.edgeMap edge) = second.edgeMap edge :=
  first.targetEdgeEquivOfSiteEq_edgeMap second site_eq edge

@[simp]
private theorem ODeletion.sameSiteTargetIncidenceIso_lineEquiv_lineEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (line : source.incidence.Line) :
    (first.sameSiteTargetIncidenceIso second site_eq).lineEquiv
        (first.lineEquiv line) = second.lineEquiv line :=
  first.targetLineEquiv_lineEquiv second line

@[simp]
private theorem ODeletion.sameSiteTargetIncidenceIso_linkEquiv_linkEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (link : source.incidence.Link) :
    (first.sameSiteTargetIncidenceIso second site_eq).linkEquiv
        (first.linkEquiv link) = second.linkEquiv link :=
  first.targetLinkEquiv_linkEquiv second link

@[simp]
private theorem ODeletion.sameSiteTargetIncidenceIso_bottomEndEquiv_bottomEndEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (endEdge : source.incidence.BottomEnd) :
    (first.sameSiteTargetIncidenceIso second site_eq).bottomEndEquiv
        (first.bottomEndEquiv endEdge) = second.bottomEndEquiv endEdge := by
  apply Subtype.ext
  change
    (first.sameSiteTargetIncidenceIso second site_eq).edgeEquiv
        (first.bottomEndEquiv endEdge).1 =
      (second.bottomEndEquiv endEdge).1
  rw [first.bottomEndEquiv_edge, second.bottomEndEquiv_edge,
    first.sameSiteTargetIncidenceIso_edgeEquiv_edgeMap]

@[simp]
private theorem ODeletion.sameSiteTargetIncidenceIso_topEndEquiv_topEndEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (endEdge : source.incidence.TopEnd) :
    (first.sameSiteTargetIncidenceIso second site_eq).topEndEquiv
        (first.topEndEquiv endEdge) = second.topEndEquiv endEdge := by
  apply Subtype.ext
  change
    (first.sameSiteTargetIncidenceIso second site_eq).edgeEquiv
        (first.topEndEquiv endEdge).1 =
      (second.topEndEquiv endEdge).1
  rw [first.topEndEquiv_edge, second.topEndEquiv_edge,
    first.sameSiteTargetIncidenceIso_edgeEquiv_edgeMap]

/-- Exact uniqueness, up to molecule-data renaming, of the target of deleting
one fixed oriented O-site. -/
noncomputable def ODeletion.sameSiteTargetIso
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site) :
    MoleculeDataIso firstTarget secondTarget where
  incidenceIso := first.sameSiteTargetIncidenceIso second site_eq
  bounds_eq := first.bounds_eq.symm.trans second.bounds_eq
  atomLayer_map atom := by
    rcases first.atomEquiv.surjective atom with ⟨sourceAtom, rfl⟩
    rw [first.sameSiteTargetIncidenceIso_atomEquiv_atomEquiv]
    calc
      (secondTarget.layers.atomLayer
          (second.atomEquiv
            ((Equiv.cast
              (congrArg RetainedODeletionAtom site_eq)) sourceAtom))).1 =
          (source.layers.atomLayer
            ((Equiv.cast
              (congrArg RetainedODeletionAtom site_eq)) sourceAtom).1).1 := by
        have hmap := congrArg Subtype.val
          (second.atomLayer_map
            ((Equiv.cast
              (congrArg RetainedODeletionAtom site_eq)) sourceAtom))
        simpa only [AtomLayer.val_cast] using hmap
      _ = (source.layers.atomLayer sourceAtom.1).1 := by
        rw [retainedODeletionAtom_cast_val site_eq sourceAtom]
      _ = (firstTarget.layers.atomLayer
          (first.atomEquiv sourceAtom)).1 := by
        have hmap := congrArg Subtype.val (first.atomLayer_map sourceAtom)
        simpa only [AtomLayer.val_cast] using hmap.symm
  startLayer_map line := by
    rcases first.lineEquiv.surjective line with ⟨sourceLine, rfl⟩
    rw [first.sameSiteTargetIncidenceIso_lineEquiv_lineEquiv]
    calc
      (secondTarget.layers.startLayer
          (second.lineEquiv sourceLine)).1 =
          (source.layers.startLayer sourceLine).1 := by
        have hmap := congrArg Subtype.val
          (second.startLayer_map sourceLine)
        simpa only [AtomLayer.val_cast] using hmap
      _ = (firstTarget.layers.startLayer
          (first.lineEquiv sourceLine)).1 := by
        have hmap := congrArg Subtype.val
          (first.startLayer_map sourceLine)
        simpa only [AtomLayer.val_cast] using hmap.symm
  finishLayer_map line := by
    rcases first.lineEquiv.surjective line with ⟨sourceLine, rfl⟩
    rw [first.sameSiteTargetIncidenceIso_lineEquiv_lineEquiv]
    calc
      FinishLayer.exactCode
          (secondTarget.layers.finishLayer
            (second.lineEquiv sourceLine)) =
          FinishLayer.exactCode
            (source.layers.finishLayer sourceLine) := by
        have hmap := congrArg FinishLayer.exactCode
          (second.finishLayer_map sourceLine)
        simpa only [FinishLayer.exactCode_cast] using hmap
      _ = FinishLayer.exactCode
          (firstTarget.layers.finishLayer
            (first.lineEquiv sourceLine)) := by
        have hmap := congrArg FinishLayer.exactCode
          (first.finishLayer_map sourceLine)
        simpa only [FinishLayer.exactCode_cast] using hmap.symm
  linkEnds_map link := by
    rcases first.linkEquiv.surjective link with ⟨sourceLink, rfl⟩
    rw [first.sameSiteTargetIncidenceIso_linkEquiv_linkEquiv]
    rw [second.linkEnds_map, first.linkEnds_map]
    induction source.links.linkEnds sourceLink using Sym2.inductionOn with
    | _ firstEnd secondEnd =>
        simp

/-- The same-site target isomorphism commutes with the two edge quotient
maps. -/
@[simp]
theorem ODeletion.sameSiteTargetIso_edgeEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (edge : source.incidence.Edge) :
    (first.sameSiteTargetIso second site_eq).incidenceIso.edgeEquiv
        (first.edgeMap edge) = second.edgeMap edge :=
  first.sameSiteTargetIncidenceIso_edgeEquiv_edgeMap second site_eq edge

/-- The same-site target isomorphism commutes with the particle-line maps. -/
@[simp]
theorem ODeletion.sameSiteTargetIso_lineEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (line : source.incidence.Line) :
    (first.sameSiteTargetIso second site_eq).incidenceIso.lineEquiv
        (first.lineEquiv line) = second.lineEquiv line :=
  first.sameSiteTargetIncidenceIso_lineEquiv_lineEquiv second site_eq line

/-- The same-site target isomorphism commutes with the initial-link maps. -/
@[simp]
theorem ODeletion.sameSiteTargetIso_linkEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (link : source.incidence.Link) :
    (first.sameSiteTargetIso second site_eq).incidenceIso.linkEquiv
        (first.linkEquiv link) = second.linkEquiv link :=
  first.sameSiteTargetIncidenceIso_linkEquiv_linkEquiv second site_eq link

/-- The same-site target isomorphism commutes with the certified bottom-end
maps. -/
@[simp]
theorem ODeletion.sameSiteTargetIso_bottomEndEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (endEdge : source.incidence.BottomEnd) :
    (first.sameSiteTargetIso second site_eq).incidenceIso.bottomEndEquiv
        (first.bottomEndEquiv endEdge) = second.bottomEndEquiv endEdge :=
  first.sameSiteTargetIncidenceIso_bottomEndEquiv_bottomEndEquiv
    second site_eq endEdge

/-- The same-site target isomorphism commutes with the certified top-end
maps. -/
@[simp]
theorem ODeletion.sameSiteTargetIso_topEndEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (site_eq : first.site = second.site)
    (endEdge : source.incidence.TopEnd) :
    (first.sameSiteTargetIso second site_eq).incidenceIso.topEndEquiv
        (first.topEndEquiv endEdge) = second.topEndEquiv endEdge :=
  first.sameSiteTargetIncidenceIso_topEndEquiv_topEndEquiv
    second site_eq endEdge

/-- Deleting a site yields a C-molecule if every source atom other than the
deleted atom is already of kind C. -/
theorem ODeletion.target_isCMolecule_of_other_atoms_c
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other_atoms_c : ∀ atom : source.incidence.Atom,
      atom ≠ deletion.site.atom → source.incidence.atomKind atom = .C) :
    target.IsCMolecule := by
  intro targetAtom
  rcases deletion.atomEquiv.surjective targetAtom with ⟨sourceAtom, rfl⟩
  exact (deletion.atomKind_map sourceAtom).trans
    (other_atoms_c sourceAtom.1 sourceAtom.2)

/-! ## Intrinsic branch pairing at one deleted atom -/

/-- Exchange the two stored particle strands of an O-deletion site. -/
def ODeletionSite.swap {M : RawIncidence}
    (site : ODeletionSite M) : ODeletionSite M where
  atom := site.atom
  isO := site.isO
  first := site.second
  second := site.first
  bottom_edges edge := by
    rw [site.bottom_edges]
    exact or_comm
  top_edges edge := by
    rw [site.top_edges]
    exact or_comm
  four_edges := by
    have sets_eq :
        ({site.second.lower, site.second.upper,
            site.first.lower, site.first.upper} : Finset M.Edge) =
          {site.first.lower, site.first.upper,
            site.second.lower, site.second.upper} := by
      ext edge
      simp only [Finset.mem_insert, Finset.mem_singleton]
      aesop
    rw [sets_eq]
    exact site.four_edges
  distinct_lines := site.distinct_lines.symm

@[simp] theorem ODeletionSite.swap_atom {M : RawIncidence}
    (site : ODeletionSite M) : site.swap.atom = site.atom :=
  rfl

@[simp] theorem ODeletionSite.swap_first {M : RawIncidence}
    (site : ODeletionSite M) : site.swap.first = site.second :=
  rfl

@[simp] theorem ODeletionSite.swap_second {M : RawIncidence}
    (site : ODeletionSite M) : site.swap.second = site.first :=
  rfl

@[simp] theorem ODeletionSite.removedEdges_swap {M : RawIncidence}
    (site : ODeletionSite M) : site.swap.removedEdges = site.removedEdges := by
  ext edge
  simp only [ODeletionSite.mem_removedEdges_iff, swap_first, swap_second]
  aesop

private theorem ODeletionSite.eq_of_atom_and_strand_edges_eq
    {M : RawIncidence}
    (first second : ODeletionSite M)
    (atom_eq : first.atom = second.atom)
    (firstLower : first.first.lower = second.first.lower)
    (firstUpper : first.first.upper = second.first.upper)
    (secondLower : first.second.lower = second.second.lower)
    (secondUpper : first.second.upper = second.second.upper) :
    first = second := by
  cases first with
  | mk firstAtom firstIsO firstFirst firstSecond firstBottom firstTop
      firstFour firstDistinct =>
    cases second with
    | mk secondAtom secondIsO secondFirst secondSecond secondBottom secondTop
      secondFour secondDistinct =>
      dsimp at atom_eq firstLower firstUpper secondLower secondUpper ⊢
      subst secondAtom
      cases firstFirst with
      | mk firstFirstLower firstFirstUpper firstFirstSerial =>
        cases secondFirst with
        | mk secondFirstLower secondFirstUpper secondFirstSerial =>
          dsimp at firstLower firstUpper
          subst secondFirstLower
          subst secondFirstUpper
          cases firstSecond with
          | mk firstSecondLower firstSecondUpper firstSecondSerial =>
            cases secondSecond with
            | mk secondSecondLower secondSecondUpper secondSecondSerial =>
              dsimp at secondLower secondUpper
              subst secondSecondLower
              subst secondSecondUpper
              rfl

/-- Two oriented O-sites list the same two strands in the same order or in
the opposite order. -/
def ODeletionSite.BranchesAgreeUpToSwap {M : RawIncidence}
    (first second : ODeletionSite M) : Prop :=
  (first.first.lower = second.first.lower ∧
      first.first.upper = second.first.upper ∧
      first.second.lower = second.second.lower ∧
      first.second.upper = second.second.upper) ∨
    (first.first.lower = second.second.lower ∧
      first.first.upper = second.second.upper ∧
      first.second.lower = second.first.lower ∧
      first.second.upper = second.first.upper)

/-- On a well-formed particle-line presentation, two O-sites at the same
atom differ at most by exchanging their two stored strands. -/
theorem ODeletionSite.branchesAgreeUpToSwap_of_atom_eq
    {M : RawIncidence}
    (hpath : M.LinePathWellFormed)
    (first second : ODeletionSite M)
    (atom_eq : first.atom = second.atom) :
    first.BranchesAgreeUpToSwap second := by
  have secondFirstSerial :
      M.SerialAt first.atom second.first.lower second.first.upper := by
    simpa only [atom_eq] using second.first.serial
  have secondSecondSerial :
      M.SerialAt first.atom second.second.lower second.second.upper := by
    simpa only [atom_eq] using second.second.serial
  have firstLowerAtSecond :
      M.EdgeAtAtomOnSide second.atom .bottom first.first.lower := by
    simpa only [← atom_eq] using first.first.serial.1
  rcases (second.bottom_edges first.first.lower).mp firstLowerAtSecond with
    firstLower | firstLower
  · have firstPair := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge first.first.lower)
      rfl (congrArg M.lineOfEdge firstLower.symm)
      first.first.serial secondFirstSerial
    have secondLowerAtSecond :
        M.EdgeAtAtomOnSide second.atom .bottom first.second.lower := by
      simpa only [← atom_eq] using first.second.serial.1
    have secondLower : first.second.lower = second.second.lower := by
      rcases (second.bottom_edges first.second.lower).mp secondLowerAtSecond with
        h | h
      · exact False.elim
          (first.first_lower_ne_second_lower (firstLower.trans h.symm))
      · exact h
    have secondPair := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge first.second.lower)
      rfl (congrArg M.lineOfEdge secondLower.symm)
      first.second.serial secondSecondSerial
    exact Or.inl ⟨firstPair.1, firstPair.2, secondPair.1, secondPair.2⟩
  · have firstPair := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge first.first.lower)
      rfl (congrArg M.lineOfEdge firstLower.symm)
      first.first.serial secondSecondSerial
    have secondLowerAtSecond :
        M.EdgeAtAtomOnSide second.atom .bottom first.second.lower := by
      simpa only [← atom_eq] using first.second.serial.1
    have secondLower : first.second.lower = second.first.lower := by
      rcases (second.bottom_edges first.second.lower).mp secondLowerAtSecond with
        h | h
      · exact h
      · exact False.elim
          (first.first_lower_ne_second_lower (firstLower.trans h.symm))
    have secondPair := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge first.second.lower)
      rfl (congrArg M.lineOfEdge secondLower.symm)
      first.second.serial secondFirstSerial
    exact Or.inr ⟨firstPair.1, firstPair.2, secondPair.1, secondPair.2⟩

/-- Two O-deletion sites at one atom are equal after at most exchanging their
two stored strands. -/
theorem ODeletionSite.eq_or_eq_swap_of_atom_eq
    {M : RawIncidence}
    (hpath : M.LinePathWellFormed)
    (first second : ODeletionSite M)
    (atom_eq : first.atom = second.atom) :
    first = second ∨ first = second.swap := by
  rcases first.branchesAgreeUpToSwap_of_atom_eq hpath second atom_eq with
    aligned | swapped
  · exact Or.inl (first.eq_of_atom_and_strand_edges_eq second atom_eq
      aligned.1 aligned.2.1 aligned.2.2.1 aligned.2.2.2)
  · exact Or.inr (first.eq_of_atom_and_strand_edges_eq second.swap
      atom_eq swapped.1 swapped.2.1 swapped.2.2.1 swapped.2.2.2)

private def ODeletion.swapRetainedEdgeEquiv
    {source target : MoleculeData}
    (deletion : ODeletion source target) :
    RetainedODeletionEdge deletion.site.swap ≃
      RetainedODeletionEdge deletion.site where
  toFun edge := ⟨edge.1, by
    simpa only [ODeletionSite.removedEdges_swap] using edge.2⟩
  invFun edge := ⟨edge.1, by
    simpa only [ODeletionSite.removedEdges_swap] using edge.2⟩
  left_inv edge := by apply Subtype.ext; rfl
  right_inv edge := by apply Subtype.ext; rfl

private def swapOldTargetEdgeEquiv
    (target : RawIncidence) (first second : target.Edge) :
    OldTargetEdge target first second ≃
      OldTargetEdge target second first where
  toFun edge := ⟨edge.1, edge.2.2, edge.2.1⟩
  invFun edge := ⟨edge.1, edge.2.2, edge.2.1⟩
  left_inv edge := by apply Subtype.ext; rfl
  right_inv edge := by apply Subtype.ext; rfl

private def ODeletion.swapSurvivingEdgeEquiv
    {source target : MoleculeData}
    (deletion : ODeletion source target) :
    RetainedODeletionEdge deletion.site.swap ≃
      OldTargetEdge target.incidence deletion.secondReplacement
        deletion.firstReplacement :=
  deletion.swapRetainedEdgeEquiv.trans
    (deletion.survivingEdgeEquiv.trans
      (swapOldTargetEdgeEquiv target.incidence
        deletion.firstReplacement deletion.secondReplacement))

@[simp]
private theorem ODeletion.swapSurvivingEdgeEquiv_val
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (edge : RetainedODeletionEdge deletion.site.swap) :
    (deletion.swapSurvivingEdgeEquiv edge).1 =
      (deletion.survivingEdgeEquiv
        (deletion.swapRetainedEdgeEquiv edge)).1 :=
  rfl

/-- Exchange the two named strands and replacement edges in a deletion
certificate without changing its source, target, or carrier maps. -/
def ODeletion.swapSite
    {source target : MoleculeData}
    (deletion : ODeletion source target) : ODeletion source target where
  sourceWellFormed := deletion.sourceWellFormed
  targetWellFormed := deletion.targetWellFormed
  site := deletion.site.swap
  firstReplacement := deletion.secondReplacement
  secondReplacement := deletion.firstReplacement
  replacements_ne := deletion.replacements_ne.symm
  edgeMap := deletion.edgeMap
  edgeMap_first_lower := deletion.edgeMap_second_lower
  edgeMap_first_upper := deletion.edgeMap_second_upper
  edgeMap_second_lower := deletion.edgeMap_first_lower
  edgeMap_second_upper := deletion.edgeMap_first_upper
  edgeMap_surjective := deletion.edgeMap_surjective
  edgeMap_eq_iff first second := by
    rw [deletion.edgeMap_eq_iff]
    change
      (first = second ∨
          (first ∈ deletion.site.first.edges ∧
            second ∈ deletion.site.first.edges) ∨
          (first ∈ deletion.site.second.edges ∧
            second ∈ deletion.site.second.edges)) ↔
        (first = second ∨
          (first ∈ deletion.site.second.edges ∧
            second ∈ deletion.site.second.edges) ∨
          (first ∈ deletion.site.first.edges ∧
            second ∈ deletion.site.first.edges))
    aesop
  atomEquiv := deletion.atomEquiv
  survivingEdgeEquiv := deletion.swapSurvivingEdgeEquiv
  survivingEdgeEquiv_coe edge := by
    rw [deletion.swapSurvivingEdgeEquiv_val]
    exact deletion.survivingEdgeEquiv_coe
      (deletion.swapRetainedEdgeEquiv edge)
  portEquiv := deletion.portEquiv
  lineEquiv := deletion.lineEquiv
  linkEquiv := deletion.linkEquiv
  atomKind_map := deletion.atomKind_map
  survivingEdgeForm_map edge := by
    exact deletion.survivingEdgeForm_map
      (deletion.swapRetainedEdgeEquiv edge)
  firstReplacementForm := deletion.secondReplacementForm
  secondReplacementForm := deletion.firstReplacementForm
  portAtom_map := deletion.portAtom_map
  portSide_map := deletion.portSide_map
  portEdge_map := deletion.portEdge_map
  lineOfEdge_map := deletion.lineOfEdge_map
  bounds_eq := deletion.bounds_eq
  atomLayer_map := deletion.atomLayer_map
  startLayer_map := deletion.startLayer_map
  finishLayer_map := deletion.finishLayer_map
  bottomEndEquiv := deletion.bottomEndEquiv
  bottomEndEquiv_edge := deletion.bottomEndEquiv_edge
  topEndEquiv := deletion.topEndEquiv
  topEndEquiv_edge := deletion.topEndEquiv_edge
  linkEnds_map := deletion.linkEnds_map
  sameMaximalOvSegment_iff := deletion.sameMaximalOvSegment_iff

private structure ODeletionSameAtomTargetIsoWitness
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget) where
  targetIso : MoleculeDataIso firstTarget secondTarget
  edgeEquiv_map : ∀ edge : source.incidence.Edge,
    targetIso.incidenceIso.edgeEquiv (first.edgeMap edge) =
      second.edgeMap edge
  lineEquiv_map : ∀ line : source.incidence.Line,
    targetIso.incidenceIso.lineEquiv (first.lineEquiv line) =
      second.lineEquiv line
  linkEquiv_map : ∀ link : source.incidence.Link,
    targetIso.incidenceIso.linkEquiv (first.linkEquiv link) =
      second.linkEquiv link
  bottomEndEquiv_map : ∀ endEdge : source.incidence.BottomEnd,
    targetIso.incidenceIso.bottomEndEquiv (first.bottomEndEquiv endEdge) =
      second.bottomEndEquiv endEdge
  topEndEquiv_map : ∀ endEdge : source.incidence.TopEnd,
    targetIso.incidenceIso.topEndEquiv (first.topEndEquiv endEdge) =
      second.topEndEquiv endEdge

private theorem ODeletion.sameAtomTargetIsoWitness_nonempty
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom) :
    Nonempty (ODeletionSameAtomTargetIsoWitness first second) := by
  rcases first.site.eq_or_eq_swap_of_atom_eq
      first.sourceWellFormed.linePathWellFormed second.site atom_eq with
    site_eq | site_swap
  · exact ⟨{
      targetIso := first.sameSiteTargetIso second site_eq
      edgeEquiv_map := first.sameSiteTargetIso_edgeEquiv_map second site_eq
      lineEquiv_map := first.sameSiteTargetIso_lineEquiv_map second site_eq
      linkEquiv_map := first.sameSiteTargetIso_linkEquiv_map second site_eq
      bottomEndEquiv_map :=
        first.sameSiteTargetIso_bottomEndEquiv_map second site_eq
      topEndEquiv_map :=
        first.sameSiteTargetIso_topEndEquiv_map second site_eq
    }⟩
  · let swappedSecond := second.swapSite
    have swappedSite_eq : first.site = swappedSecond.site := site_swap
    exact ⟨{
      targetIso := first.sameSiteTargetIso swappedSecond swappedSite_eq
      edgeEquiv_map :=
        first.sameSiteTargetIso_edgeEquiv_map swappedSecond swappedSite_eq
      lineEquiv_map :=
        first.sameSiteTargetIso_lineEquiv_map swappedSecond swappedSite_eq
      linkEquiv_map :=
        first.sameSiteTargetIso_linkEquiv_map swappedSecond swappedSite_eq
      bottomEndEquiv_map :=
        first.sameSiteTargetIso_bottomEndEquiv_map swappedSecond swappedSite_eq
      topEndEquiv_map :=
        first.sameSiteTargetIso_topEndEquiv_map swappedSecond swappedSite_eq
    }⟩

private noncomputable def ODeletion.sameAtomTargetIsoWitness
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom) :
    ODeletionSameAtomTargetIsoWitness first second :=
  Classical.choice (first.sameAtomTargetIsoWitness_nonempty second atom_eq)

/-- Exact uniqueness, up to molecule-data renaming, of the target of deleting
one fixed O-atom. The two site records may name its strands in either order. -/
noncomputable def ODeletion.sameAtomTargetIso
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom) :
    MoleculeDataIso firstTarget secondTarget :=
  (first.sameAtomTargetIsoWitness second atom_eq).targetIso

/-- The same-atom target isomorphism commutes with the edge quotient maps. -/
@[simp]
theorem ODeletion.sameAtomTargetIso_edgeEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom)
    (edge : source.incidence.Edge) :
    (first.sameAtomTargetIso second atom_eq).incidenceIso.edgeEquiv
        (first.edgeMap edge) = second.edgeMap edge :=
  (first.sameAtomTargetIsoWitness second atom_eq).edgeEquiv_map edge

/-- The same-atom target isomorphism commutes with particle-line maps. -/
@[simp]
theorem ODeletion.sameAtomTargetIso_lineEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom)
    (line : source.incidence.Line) :
    (first.sameAtomTargetIso second atom_eq).incidenceIso.lineEquiv
        (first.lineEquiv line) = second.lineEquiv line :=
  (first.sameAtomTargetIsoWitness second atom_eq).lineEquiv_map line

/-- The same-atom target isomorphism commutes with initial-link maps. -/
@[simp]
theorem ODeletion.sameAtomTargetIso_linkEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom)
    (link : source.incidence.Link) :
    (first.sameAtomTargetIso second atom_eq).incidenceIso.linkEquiv
        (first.linkEquiv link) = second.linkEquiv link :=
  (first.sameAtomTargetIsoWitness second atom_eq).linkEquiv_map link

/-- The same-atom target isomorphism commutes with bottom-end maps. -/
@[simp]
theorem ODeletion.sameAtomTargetIso_bottomEndEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom)
    (endEdge : source.incidence.BottomEnd) :
    (first.sameAtomTargetIso second atom_eq).incidenceIso.bottomEndEquiv
        (first.bottomEndEquiv endEdge) = second.bottomEndEquiv endEdge :=
  (first.sameAtomTargetIsoWitness second atom_eq).bottomEndEquiv_map endEdge

/-- The same-atom target isomorphism commutes with top-end maps. -/
@[simp]
theorem ODeletion.sameAtomTargetIso_topEndEquiv_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom)
    (endEdge : source.incidence.TopEnd) :
    (first.sameAtomTargetIso second atom_eq).incidenceIso.topEndEquiv
        (first.topEndEquiv endEdge) = second.topEndEquiv endEdge :=
  (first.sameAtomTargetIsoWitness second atom_eq).topEndEquiv_map endEdge

/-- Same-atom deletion branches form a line-coherent terminal diamond as
soon as either branch is supplied with a terminal completion. -/
noncomputable def ODeletionLineCoherentTerminalDiamondWitness.of_same_atom
    {source firstTarget secondTarget normal : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom)
    (completion : AllODeletion firstTarget normal) :
    ODeletionLineCoherentTerminalDiamondWitness first second := by
  cases completion with
  | done data wellFormed isCMolecule =>
      let targetIso := first.sameAtomTargetIso second atom_eq
      exact {
        leftNormal := firstTarget
        rightNormal := secondTarget
        leftCompletion := AllODeletion.done firstTarget wellFormed isCMolecule
        rightCompletion := AllODeletion.done secondTarget
          (targetIso.wellFormed wellFormed)
          (targetIso.incidenceIso.isCMolecule isCMolecule)
        targetIso := targetIso
        lineEquiv_map := by
          intro line
          exact first.sameAtomTargetIso_lineEquiv_map second atom_eq line
      }
  | @step _ middle _ next rest =>
      let sourceIso := first.sameAtomTargetIso second atom_eq
      let transportedNext := next.precomposeSourceIso sourceIso
      exact {
        leftNormal := normal
        rightNormal := normal
        leftCompletion := AllODeletion.step next rest
        rightCompletion := AllODeletion.step transportedNext rest
        targetIso := MoleculeDataIso.refl normal
        lineEquiv_map := by
          intro line
          change rest.lineEquiv (next.lineEquiv (first.lineEquiv line)) =
            rest.lineEquiv
              (transportedNext.lineEquiv (second.lineEquiv line))
          apply congrArg rest.lineEquiv
          rw [ODeletion.precomposeSourceIso_lineEquiv_apply]
          apply congrArg next.lineEquiv
          apply sourceIso.incidenceIso.lineEquiv.injective
          rw [Equiv.apply_symm_apply]
          exact first.sameAtomTargetIso_lineEquiv_map second atom_eq line
      }

/-- Same-atom branches ending immediately in C-molecules form a
line-coherent terminal diamond. -/
noncomputable def
    ODeletionLineCoherentTerminalDiamondWitness.of_same_atom_terminal
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom)
    (hC : firstTarget.IsCMolecule) :
    ODeletionLineCoherentTerminalDiamondWitness first second :=
  .of_same_atom first second atom_eq
    (AllODeletion.done firstTarget first.targetWellFormed hC)

/-- Two branches deleting the only possible O-atom form a line-coherent
terminal diamond, independently of the stored ordering of its strands. -/
noncomputable def
    ODeletionLineCoherentTerminalDiamondWitness.of_same_atom_only_o_atom
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (atom_eq : first.site.atom = second.site.atom)
    (other_atoms_c : ∀ atom : source.incidence.Atom,
      atom ≠ first.site.atom → source.incidence.atomKind atom = .C) :
    ODeletionLineCoherentTerminalDiamondWitness first second :=
  .of_same_atom_terminal first second atom_eq
    (first.target_isCMolecule_of_other_atoms_c other_atoms_c)

/-- Every local O-deletion peak from a source with at most one O-atom has a
line-coherent terminal diamond. -/
theorem oDeletionLineCoherentTerminalDiamond_of_subsingleton_oAtoms
    {source : MoleculeData}
    [Subsingleton source.incidence.OAtom]
    {firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget) :
    Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second) := by
  have atom_eq : first.site.atom = second.site.atom :=
    congrArg Subtype.val
      (Subsingleton.elim
        (⟨first.site.atom, first.site.isO⟩ : source.incidence.OAtom)
        (⟨second.site.atom, second.site.isO⟩ : source.incidence.OAtom))
  have other_atoms_c : ∀ atom : source.incidence.Atom,
      atom ≠ first.site.atom → source.incidence.atomKind atom = .C := by
    intro atom atom_ne
    cases atomKind_eq : source.incidence.atomKind atom with
    | C => rfl
    | O =>
        have atom_eq_site : atom = first.site.atom :=
          congrArg Subtype.val
            (Subsingleton.elim
              (⟨atom, atomKind_eq⟩ : source.incidence.OAtom)
              (⟨first.site.atom, first.site.isO⟩ :
                source.incidence.OAtom))
        exact False.elim (atom_ne atom_eq_site)
  exact ⟨.of_same_atom_only_o_atom first second atom_eq other_atoms_c⟩

/-- Once terminal completions exist, proving the full line-coherent local
criterion reduces to peaks that delete two distinct O-atoms. Same-atom peaks
are discharged by the exact immediate-target isomorphism above. -/
theorem oDeletionLineCoherentTerminalDiamondCriterion_of_distinct_atoms
    (normalization : ∀ data : MoleculeData,
      data.WellFormed → Nonempty (AllODeletedCMolecule data))
    (distinct_atoms : ∀
      {source firstTarget secondTarget : MoleculeData}
      (first : ODeletion source firstTarget)
      (second : ODeletion source secondTarget),
      first.site.atom ≠ second.site.atom →
        Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second)) :
    ODeletionLineCoherentTerminalDiamondCriterion := by
  intro source firstTarget secondTarget first second
  by_cases atom_eq : first.site.atom = second.site.atom
  · rcases normalization firstTarget first.targetWellFormed with ⟨completion⟩
    exact ⟨.of_same_atom first second atom_eq completion.deletion⟩
  · exact distinct_atoms first second atom_eq

end

end Boltzmann.Molecule
