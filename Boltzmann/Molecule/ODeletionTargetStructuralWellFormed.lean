module

public import Boltzmann.Molecule.ODeletionAtSiteCompletionBoundary
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification

/-!
# Structural well-formedness for canonical O-deletion targets

This module proves the parent-acyclicity, layer, and initial-link fields of
target well-formedness for the canonical raw O-deletion surgery.  It does not
assume a target line-path, retained-atom valence, or completed deletion.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionRawIncidenceAtSiteResult

variable {source : MoleculeData}
  {site : ODeletionSite source.incidence}
  (raw : ODeletionRawIncidenceAtSiteResult source.incidence site)
  (ends : raw.EndTransport)

local notation "targetData" =>
  oDeletionRawIncidenceTargetData source site raw ends

private theorem atomLayer_map (atom : RetainedODeletionAtom site) :
    (targetData).layers.atomLayer (raw.atomEquiv atom) =
      source.layers.atomLayer atom.1 := by
  simp [oDeletionRawIncidenceTargetData]

private theorem startLayer_map (line : source.incidence.Line) :
    (targetData).layers.startLayer (raw.lineEquiv line) =
      source.layers.startLayer line := by
  simp [oDeletionRawIncidenceTargetData]

private theorem finishLayer_map (line : source.incidence.Line) :
    (targetData).layers.finishLayer (raw.lineEquiv line) =
      source.layers.finishLayer line := by
  simp [oDeletionRawIncidenceTargetData]

private theorem linkEnds_map (link : source.incidence.Link) :
    (targetData).links.linkEnds (raw.linkEquiv link) =
      Sym2.map ends.bottomEndEquiv (source.links.linkEnds link) := by
  simp [oDeletionRawIncidenceTargetData]

private theorem linkEnds_symm (link : raw.target.Link) :
    (targetData).links.linkEnds link =
      Sym2.map ends.bottomEndEquiv
        (source.links.linkEnds (raw.linkEquiv.symm link)) := by
  calc
    (targetData).links.linkEnds link =
        (targetData).links.linkEnds
          (raw.linkEquiv (raw.linkEquiv.symm link)) :=
      congrArg (targetData).links.linkEnds
        (raw.linkEquiv.apply_symm_apply link).symm
    _ = Sym2.map ends.bottomEndEquiv
          (source.links.linkEnds (raw.linkEquiv.symm link)) :=
      linkEnds_map raw ends _

private theorem atomLayer_symm (atom : raw.target.Atom) :
    (targetData).layers.atomLayer atom =
      source.layers.atomLayer (raw.atomEquiv.symm atom).1 := by
  calc
    (targetData).layers.atomLayer atom =
        (targetData).layers.atomLayer
          (raw.atomEquiv (raw.atomEquiv.symm atom)) :=
      congrArg (targetData).layers.atomLayer
        (raw.atomEquiv.apply_symm_apply atom).symm
    _ = source.layers.atomLayer (raw.atomEquiv.symm atom).1 :=
      atomLayer_map raw ends _

private theorem startLayer_symm (line : raw.target.Line) :
    (targetData).layers.startLayer line =
      source.layers.startLayer (raw.lineEquiv.symm line) := by
  calc
    (targetData).layers.startLayer line =
        (targetData).layers.startLayer
          (raw.lineEquiv (raw.lineEquiv.symm line)) :=
      congrArg (targetData).layers.startLayer
        (raw.lineEquiv.apply_symm_apply line).symm
    _ = source.layers.startLayer (raw.lineEquiv.symm line) :=
      startLayer_map raw ends _

private theorem finishLayer_symm (line : raw.target.Line) :
    (targetData).layers.finishLayer line =
      source.layers.finishLayer (raw.lineEquiv.symm line) := by
  calc
    (targetData).layers.finishLayer line =
        (targetData).layers.finishLayer
          (raw.lineEquiv (raw.lineEquiv.symm line)) :=
      congrArg (targetData).layers.finishLayer
        (raw.lineEquiv.apply_symm_apply line).symm
    _ = source.layers.finishLayer (raw.lineEquiv.symm line) :=
      finishLayer_map raw ends _

private theorem startLayerOfBottomEnd_map
    (endEdge : source.incidence.BottomEnd) :
    (targetData).layers.startLayerOfBottomEnd
        (ends.bottomEndEquiv endEdge) =
      source.layers.startLayerOfBottomEnd endEdge := by
  unfold LayerData.startLayerOfBottomEnd
  change (targetData).layers.startLayer
      (raw.target.lineOfEdge (ends.bottomEndEquiv endEdge).1) =
    source.layers.startLayer
      (source.incidence.lineOfEdge endEdge.1)
  rw [ends.bottomEndEquiv_edge, raw.lineOfEdge_map]
  exact startLayer_map raw ends _

private theorem bounds_eq :
    (targetData).layers.bounds = source.layers.bounds := by
  rfl

/-- Every target incidence has a retained source incidence above it. -/
private theorem exists_source_edgeAtAtomOnSide
    (atom : raw.target.Atom) (side : Side) (edge : raw.target.Edge)
    (hincidence : raw.target.EdgeAtAtomOnSide atom side edge) :
    ∃ sourceEdge : source.incidence.Edge,
      source.incidence.EdgeAtAtomOnSide
          (raw.atomEquiv.symm atom).1 side sourceEdge ∧
        raw.edgeMap sourceEdge = edge := by
  rw [raw.target.edgeAtAtomOnSide_iff] at hincidence
  rcases hincidence with ⟨targetPort, hPortAtom, hPortSide, hPortEdge⟩
  let retainedPort : RetainedODeletionPort site :=
    raw.portEquiv.symm targetPort
  refine ⟨source.incidence.portEdge retainedPort.1, ?_, ?_⟩
  · rw [source.incidence.edgeAtAtomOnSide_iff]
    refine ⟨retainedPort.1, ?_, ?_, rfl⟩
    · have hSubtype :
          (⟨source.incidence.portAtom retainedPort.1, retainedPort.2⟩ :
            RetainedODeletionAtom site) = raw.atomEquiv.symm atom := by
        apply raw.atomEquiv.injective
        calc
          raw.atomEquiv
                ⟨source.incidence.portAtom retainedPort.1, retainedPort.2⟩ =
              raw.target.portAtom (raw.portEquiv retainedPort) :=
            (raw.portAtom_map retainedPort).symm
          _ = raw.target.portAtom targetPort := by simp [retainedPort]
          _ = atom := hPortAtom
          _ = raw.atomEquiv (raw.atomEquiv.symm atom) := by simp
      exact congrArg Subtype.val hSubtype
    · calc
        source.incidence.portSide retainedPort.1 =
            raw.target.portSide (raw.portEquiv retainedPort) :=
          (raw.portSide_map retainedPort).symm
        _ = raw.target.portSide targetPort := by simp [retainedPort]
        _ = side := hPortSide
  · calc
      raw.edgeMap (source.incidence.portEdge retainedPort.1) =
          raw.target.portEdge (raw.portEquiv retainedPort) :=
        (raw.portEdge_map retainedPort).symm
      _ = raw.target.portEdge targetPort := by simp [retainedPort]
      _ = edge := hPortEdge

/-- One target parent step lifts to either one ordinary source parent step or
the two source steps through the deleted O atom. -/
private theorem parent_transGen_source
    (hpath : source.incidence.LinePathWellFormed)
    {targetParent targetChild : raw.target.Atom}
    (hparent : raw.target.Parent targetParent targetChild) :
    Relation.TransGen source.incidence.Parent
      (raw.atomEquiv.symm targetParent).1
      (raw.atomEquiv.symm targetChild).1 := by
  rcases hparent with ⟨targetEdge, htargetVia⟩
  obtain ⟨bottomLift, hbottom, hbottomMap⟩ :=
    exists_source_edgeAtAtomOnSide raw targetParent .bottom targetEdge
      htargetVia.2.1
  obtain ⟨topLift, htop, htopMap⟩ :=
    exists_source_edgeAtAtomOnSide raw targetChild .top targetEdge
      htargetVia.2.2
  rcases (raw.edgeMap_eq_iff bottomLift topLift).mp
      (hbottomMap.trans htopMap.symm) with
    hsame | hfirst | hsecond
  · subst topLift
    have hbond : source.incidence.edgeForm bottomLift = .bond :=
      hpath.edgeForm_eq_bond_of_bottom_top_incidence hbottom htop
    exact Relation.TransGen.single
      ⟨bottomLift, hbond, hbottom, htop⟩
  · have hbottomCases :
        bottomLift = site.first.lower ∨ bottomLift = site.first.upper := by
      simpa [OStrandAt.edges] using hfirst.1
    have htopCases :
        topLift = site.first.lower ∨ topLift = site.first.upper := by
      simpa [OStrandAt.edges] using hfirst.2
    have hbottomEq : bottomLift = site.first.upper := by
      rcases hbottomCases with hEq | hEq
      · exfalso
        have hatom :
            (raw.atomEquiv.symm targetParent).1 = site.atom :=
          hpath.eq_atom_of_edgeAtAtomOnSide hbottom (by
            simpa [hEq] using site.first.serial.1)
        exact (raw.atomEquiv.symm targetParent).2 hatom
      · exact hEq
    have htopEq : topLift = site.first.lower := by
      rcases htopCases with hEq | hEq
      · exact hEq
      · exfalso
        have hatom :
            (raw.atomEquiv.symm targetChild).1 = site.atom :=
          hpath.eq_atom_of_edgeAtAtomOnSide htop (by
            simpa [hEq] using site.first.serial.2.1)
        exact (raw.atomEquiv.symm targetChild).2 hatom
    have hreplacementBond :
        raw.target.edgeForm raw.firstReplacement = .bond := by
      calc
        raw.target.edgeForm raw.firstReplacement =
            raw.target.edgeForm (raw.edgeMap bottomLift) := by
          rw [hbottomEq, raw.edgeMap_first_upper]
        _ = raw.target.edgeForm targetEdge := congrArg _ hbottomMap
        _ = .bond := htargetVia.1
    have hbonds :=
      raw.firstReplacementForm.result_eq_bond_iff.mp hreplacementBond
    have hparentToSite : source.incidence.Parent
        (raw.atomEquiv.symm targetParent).1 site.atom := by
      refine ⟨site.first.upper, hbonds.2, ?_, site.first.serial.2.1⟩
      simpa [hbottomEq] using hbottom
    have hsiteToChild : source.incidence.Parent site.atom
        (raw.atomEquiv.symm targetChild).1 := by
      refine ⟨site.first.lower, hbonds.1, site.first.serial.1, ?_⟩
      simpa [htopEq] using htop
    exact (Relation.TransGen.single hparentToSite).trans
      (Relation.TransGen.single hsiteToChild)
  · have hbottomCases :
        bottomLift = site.second.lower ∨ bottomLift = site.second.upper := by
      simpa [OStrandAt.edges] using hsecond.1
    have htopCases :
        topLift = site.second.lower ∨ topLift = site.second.upper := by
      simpa [OStrandAt.edges] using hsecond.2
    have hbottomEq : bottomLift = site.second.upper := by
      rcases hbottomCases with hEq | hEq
      · exfalso
        have hatom :
            (raw.atomEquiv.symm targetParent).1 = site.atom :=
          hpath.eq_atom_of_edgeAtAtomOnSide hbottom (by
            simpa [hEq] using site.second.serial.1)
        exact (raw.atomEquiv.symm targetParent).2 hatom
      · exact hEq
    have htopEq : topLift = site.second.lower := by
      rcases htopCases with hEq | hEq
      · exact hEq
      · exfalso
        have hatom :
            (raw.atomEquiv.symm targetChild).1 = site.atom :=
          hpath.eq_atom_of_edgeAtAtomOnSide htop (by
            simpa [hEq] using site.second.serial.2.1)
        exact (raw.atomEquiv.symm targetChild).2 hatom
    have hreplacementBond :
        raw.target.edgeForm raw.secondReplacement = .bond := by
      calc
        raw.target.edgeForm raw.secondReplacement =
            raw.target.edgeForm (raw.edgeMap bottomLift) := by
          rw [hbottomEq, raw.edgeMap_second_upper]
        _ = raw.target.edgeForm targetEdge := congrArg _ hbottomMap
        _ = .bond := htargetVia.1
    have hbonds :=
      raw.secondReplacementForm.result_eq_bond_iff.mp hreplacementBond
    have hparentToSite : source.incidence.Parent
        (raw.atomEquiv.symm targetParent).1 site.atom := by
      refine ⟨site.second.upper, hbonds.2, ?_, site.second.serial.2.1⟩
      simpa [hbottomEq] using hbottom
    have hsiteToChild : source.incidence.Parent site.atom
        (raw.atomEquiv.symm targetChild).1 := by
      refine ⟨site.second.lower, hbonds.1, site.second.serial.1, ?_⟩
      simpa [htopEq] using htop
    exact (Relation.TransGen.single hparentToSite).trans
      (Relation.TransGen.single hsiteToChild)

/-- A nonempty target parent path reflects to a nonempty source parent path. -/
private theorem parentPath_source
    (hpath : source.incidence.LinePathWellFormed)
    {first last : raw.target.Atom}
    (walk : Relation.TransGen raw.target.Parent first last) :
    Relation.TransGen source.incidence.Parent
      (raw.atomEquiv.symm first).1 (raw.atomEquiv.symm last).1 := by
  induction walk using Relation.TransGen.trans_induction_on with
  | single hparent => exact parent_transGen_source raw hpath hparent
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Contracting an O atom cannot create a directed parent cycle. -/
theorem parentAcyclic (hsource : source.WellFormed) :
    raw.target.ParentAcyclic := by
  intro targetAtom hcycle
  have hsourceCycle := parentPath_source raw hsource.linePathWellFormed hcycle
  exact hsource.parentAcyclic _ hsourceCycle

/-- Target atom/line incidence reflects to the retained source atom and the
source line named by the line equivalence. -/
private theorem atomOnLine_source
    {targetAtom : raw.target.Atom} {targetLine : raw.target.Line}
    (h : raw.target.AtomOnLine targetAtom targetLine) :
    source.incidence.AtomOnLine (raw.atomEquiv.symm targetAtom).1
      (raw.lineEquiv.symm targetLine) := by
  rcases h with ⟨targetPort, hPortAtom, hPortLine⟩
  let retainedPort : RetainedODeletionPort site :=
    raw.portEquiv.symm targetPort
  refine ⟨retainedPort.1, ?_, ?_⟩
  · have hSubtype :
        (⟨source.incidence.portAtom retainedPort.1, retainedPort.2⟩ :
          RetainedODeletionAtom site) = raw.atomEquiv.symm targetAtom := by
      apply raw.atomEquiv.injective
      calc
        raw.atomEquiv
              ⟨source.incidence.portAtom retainedPort.1, retainedPort.2⟩ =
            raw.target.portAtom (raw.portEquiv retainedPort) :=
          (raw.portAtom_map retainedPort).symm
        _ = raw.target.portAtom targetPort := by simp [retainedPort]
        _ = targetAtom := hPortAtom
        _ = raw.atomEquiv (raw.atomEquiv.symm targetAtom) := by simp
    exact congrArg Subtype.val hSubtype
  · apply raw.lineEquiv.injective
    calc
      raw.lineEquiv
            (source.incidence.lineOfEdge
              (source.incidence.portEdge retainedPort.1)) =
          raw.target.lineOfEdge
            (raw.edgeMap (source.incidence.portEdge retainedPort.1)) :=
        (raw.lineOfEdge_map _).symm
      _ = raw.target.lineOfEdge
            (raw.target.portEdge (raw.portEquiv retainedPort)) := by
        rw [raw.portEdge_map]
      _ = raw.target.lineOfEdge (raw.target.portEdge targetPort) := by
        simp [retainedPort]
      _ = targetLine := hPortLine
      _ = raw.lineEquiv (raw.lineEquiv.symm targetLine) := by simp

/-- The transported layer data is well formed.  Parent monotonicity uses the
one-or-two-step parent lift; lifespan compatibility only uses exact retained
atom/line incidence reflection. -/
theorem layerWellFormed (hsource : source.WellFormed) :
    (targetData).layers.WellFormed where
  parentLayersMonotone := by
    intro targetParent targetChild htargetParent
    have hsourcePath :=
      parent_transGen_source raw hsource.linePathWellFormed htargetParent
    have hsourceLayers :=
      hsource.layerWellFormed.atomLayer_le_of_precedes hsourcePath
    rw [atomLayer_symm raw ends targetChild,
      atomLayer_symm raw ends targetParent]
    exact hsourceLayers
  atomsWithinLifespans := by
    intro targetAtom targetLine htargetOnLine
    have hsourceOnLine := atomOnLine_source raw htargetOnLine
    have hsourceSpan := hsource.atomsWithinLifespans hsourceOnLine
    rw [startLayer_symm raw ends targetLine,
      finishLayer_symm raw ends targetLine,
      atomLayer_symm raw ends targetAtom]
    exact hsourceSpan

/-- Transport by exact link and bottom-end equivalences preserves the full
initial-link certificate.  No top-end or target line-path premise is used. -/
theorem initialLinkWellFormed (hsource : source.WellFormed) :
    (targetData).links.WellFormed (targetData).layers where
  linkEnds_injective := by
    intro first second hpairs
    have hmapped := hpairs
    rw [linkEnds_symm raw ends first,
      linkEnds_symm raw ends second] at hmapped
    have hsourcePairs :
        source.links.linkEnds (raw.linkEquiv.symm first) =
          source.links.linkEnds (raw.linkEquiv.symm second) :=
      Sym2.map.injective ends.bottomEndEquiv.injective hmapped
    have hsourceLink : raw.linkEquiv.symm first = raw.linkEquiv.symm second :=
      hsource.initialLinkWellFormed.linkEnds_injective hsourcePairs
    exact raw.linkEquiv.symm.injective hsourceLink
  ellLo_eq_one := by
    intro targetLink
    rw [bounds_eq raw ends]
    exact hsource.initialLinkWellFormed.ellLo_eq_one
      (raw.linkEquiv.symm targetLink)
  endpoints_start_at_one := by
    intro targetLink targetEnd htargetIncident
    have htargetMem : (show raw.target.BottomEnd from targetEnd) ∈
        Sym2.map ends.bottomEndEquiv
          (source.links.linkEnds (raw.linkEquiv.symm targetLink)) := by
      unfold InitialLinkData.EndIncident at htargetIncident
      rw [linkEnds_symm raw ends targetLink] at htargetIncident
      exact htargetIncident
    rcases Sym2.mem_map.mp htargetMem with
      ⟨sourceEnd, hsourceMem, hEndMap⟩
    have hsourceStart :=
      hsource.initialLinkWellFormed.endpoints_start_at_one
        (raw.linkEquiv.symm targetLink) sourceEnd hsourceMem
    unfold InitialLinkData.BottomEndStartsAtOne at hsourceStart ⊢
    rw [← hEndMap, startLayerOfBottomEnd_map raw ends]
    exact hsourceStart

end ODeletionRawIncidenceAtSiteResult

end

end Boltzmann.Molecule
