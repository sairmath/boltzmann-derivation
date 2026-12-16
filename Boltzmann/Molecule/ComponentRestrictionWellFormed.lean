module

public import Boltzmann.Molecule.ComponentRestrictionLinePathWellFormed

/-!
# Well-formedness of canonical component restrictions

This file assembles source-inherited well-formedness certificates for the
canonical complete-component restriction.  Every argument is still the
original well-formed source and a finite set of complete molecule components;
no closure or nonemptiness premise is added.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ComponentRestrictionConstruction

variable {source : MoleculeData} (hsource : source.WellFormed)
  (components : Finset source.incidence.MoleculeComponent)

private abbrev target : MoleculeData :=
  componentRestrictionData source hsource components

/-- Any source edge incident to a retained atom lies in the same selected
complete component and is therefore retained. -/
def edgeOfEdgeAtRetainedAtom
    (atom : ComponentRestrictionAtom source components)
    (edge : source.incidence.Edge) (side : Side)
    (hincidence : source.incidence.EdgeAtAtomOnSide atom.1 side edge) :
    ComponentRestrictionEdge source components := by
  let hexists := (source.mem_atomsInMoleculeComponents_iff
    components atom.1).mp atom.2
  let anchor := Classical.choose hexists
  let hsideExists := Classical.choose_spec hexists
  let anchorSide := Classical.choose hsideExists
  have hproperties := Classical.choose_spec hsideExists
  let retainedAnchor : ComponentRestrictionEdge source components :=
    ⟨anchor, (source.mem_edgesInMoleculeComponents_iff components anchor).mpr
      hproperties.1⟩
  exact retainedAnchor.ofSameMoleculeComponent edge
    (Relation.EqvGen.rel _ _
      ⟨atom.1, anchorSide, side, hproperties.2, hincidence⟩)

/-- Every source port based at a retained atom is retained. -/
def portAtRetainedAtom
    (atom : ComponentRestrictionAtom source components)
    (port : source.incidence.Port)
    (hatom : source.incidence.portAtom port = atom.1) :
    ComponentRestrictionPort source components := by
  have hincidence : source.incidence.EdgeAtAtomOnSide atom.1
      (source.incidence.portSide port) (source.incidence.portEdge port) := by
    rw [source.incidence.edgeAtAtomOnSide_iff]
    exact ⟨port, hatom, rfl, rfl⟩
  let edge := edgeOfEdgeAtRetainedAtom components atom
    (source.incidence.portEdge port) (source.incidence.portSide port) hincidence
  refine ⟨port, ?_⟩
  rw [source.mem_portsInMoleculeComponents_iff]
  exact (source.mem_edgesInMoleculeComponents_iff components edge.1).mp edge.2

/-- Exact equivalence of one source top-port fiber with its canonical target
fiber. -/
def topPortFiberNaming (atom : ComponentRestrictionAtom source components) :
    {port // port ∈ source.incidence.topPortsAt atom.1} ≃
      {port // port ∈ (componentRestrictionIncidence source hsource components).topPortsAt
        (componentRestrictionAtomNaming source components atom)} where
  toFun port := by
    have hsourcePort := (source.incidence.mem_portsAtAtomOnSide
      atom.1 .top port.1).mp port.2
    let retained := portAtRetainedAtom components atom port.1
      hsourcePort.1
    refine ⟨componentRestrictionPortNaming source components retained, ?_⟩
    exact ((componentRestrictionIncidence source hsource components).mem_portsAtAtomOnSide
      _ .top _).mpr
        ⟨(portAtom_eq_naming_iff hsource components retained atom).mpr
          hsourcePort.1, (portSide_naming hsource components retained).trans
            hsourcePort.2⟩
  invFun targetPort := by
    let retained := (componentRestrictionPortNaming source components).symm
      targetPort.1
    have hname : componentRestrictionPortNaming source components retained =
        targetPort.1 :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    have htargetPort := (componentRestrictionIncidence source hsource components
      |>.mem_portsAtAtomOnSide _ .top targetPort.1).mp targetPort.2
    refine ⟨retained.1, ?_⟩
    exact (source.incidence.mem_portsAtAtomOnSide atom.1 .top retained.1).mpr
      ⟨by
        apply (portAtom_eq_naming_iff hsource components retained atom).mp
        rw [hname]
        exact htargetPort.1,
      by
        have hside := portSide_naming hsource components retained
        rw [hname] at hside
        exact hside.symm.trans htargetPort.2⟩
  left_inv port := by
    apply Subtype.ext
    change ((componentRestrictionPortNaming source components).symm
      (componentRestrictionPortNaming source components
        (portAtRetainedAtom components atom port.1 _))).1 = port.1
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv targetPort := by
    apply Subtype.ext
    let retained := (componentRestrictionPortNaming source components).symm
      targetPort.1
    have hname : componentRestrictionPortNaming source components retained =
        targetPort.1 :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    calc
      componentRestrictionPortNaming source components
          (portAtRetainedAtom components atom retained.1 _) =
          componentRestrictionPortNaming source components retained := by
        apply congrArg (componentRestrictionPortNaming source components)
        apply Subtype.ext
        rfl
      _ = targetPort.1 := hname

/-- Exact equivalence of one source bottom-port fiber with its canonical
target fiber. -/
def bottomPortFiberNaming
    (atom : ComponentRestrictionAtom source components) :
    {port // port ∈ source.incidence.bottomPortsAt atom.1} ≃
      {port // port ∈ (componentRestrictionIncidence source hsource components).bottomPortsAt
        (componentRestrictionAtomNaming source components atom)} where
  toFun port := by
    have hsourcePort := (source.incidence.mem_portsAtAtomOnSide
      atom.1 .bottom port.1).mp port.2
    let retained := portAtRetainedAtom components atom port.1
      hsourcePort.1
    refine ⟨componentRestrictionPortNaming source components retained, ?_⟩
    exact ((componentRestrictionIncidence source hsource components).mem_portsAtAtomOnSide
      _ .bottom _).mpr
        ⟨(portAtom_eq_naming_iff hsource components retained atom).mpr
          hsourcePort.1, (portSide_naming hsource components retained).trans
            hsourcePort.2⟩
  invFun targetPort := by
    let retained := (componentRestrictionPortNaming source components).symm
      targetPort.1
    have hname : componentRestrictionPortNaming source components retained =
        targetPort.1 :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    have htargetPort := (componentRestrictionIncidence source hsource components
      |>.mem_portsAtAtomOnSide _ .bottom targetPort.1).mp targetPort.2
    refine ⟨retained.1, ?_⟩
    exact (source.incidence.mem_portsAtAtomOnSide atom.1 .bottom retained.1).mpr
      ⟨by
        apply (portAtom_eq_naming_iff hsource components retained atom).mp
        rw [hname]
        exact htargetPort.1,
      by
        have hside := portSide_naming hsource components retained
        rw [hname] at hside
        exact hside.symm.trans htargetPort.2⟩
  left_inv port := by
    apply Subtype.ext
    change ((componentRestrictionPortNaming source components).symm
      (componentRestrictionPortNaming source components
        (portAtRetainedAtom components atom port.1 _))).1 = port.1
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv targetPort := by
    apply Subtype.ext
    let retained := (componentRestrictionPortNaming source components).symm
      targetPort.1
    have hname : componentRestrictionPortNaming source components retained =
        targetPort.1 :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    calc
      componentRestrictionPortNaming source components
          (portAtRetainedAtom components atom retained.1 _) =
          componentRestrictionPortNaming source components retained := by
        apply congrArg (componentRestrictionPortNaming source components)
        apply Subtype.ext
        rfl
      _ = targetPort.1 := hname

/-- The canonical target retains the exact two top ports at every atom. -/
theorem atomsHaveTwoTopPorts :
    (componentRestrictionIncidence source hsource components).AtomsHaveTwoTopPorts := by
  unfold RawIncidence.AtomsHaveTwoTopPorts
  intro targetAtom
  let atom := (componentRestrictionAtomNaming source components).symm targetAtom
  have hname : componentRestrictionAtomNaming source components atom =
      targetAtom :=
    (componentRestrictionAtomNaming source components).apply_symm_apply _
  calc
    ((componentRestrictionIncidence source hsource components).topPortsAt
        targetAtom).card =
        ((componentRestrictionIncidence source hsource components).topPortsAt
          (componentRestrictionAtomNaming source components atom)).card :=
      congrArg (fun targetAtom =>
        ((componentRestrictionIncidence source hsource components).topPortsAt
          targetAtom).card) hname.symm
    _ = 2 := by
      calc
        ((componentRestrictionIncidence source hsource components).topPortsAt
            (componentRestrictionAtomNaming source components atom)).card =
            Fintype.card {port // port ∈
              (componentRestrictionIncidence source hsource components).topPortsAt
                (componentRestrictionAtomNaming source components atom)} :=
          (Fintype.card_coe _).symm
        _ = Fintype.card {port //
              port ∈ source.incidence.topPortsAt atom.1} :=
          (Fintype.card_congr
            (topPortFiberNaming hsource components atom)).symm
        _ = (source.incidence.topPortsAt atom.1).card :=
          Fintype.card_coe _
        _ = 2 := hsource.atomsHaveTwoTopPorts atom.1

/-- The canonical target retains the exact two bottom ports at every atom. -/
theorem atomsHaveTwoBottomPorts :
    (componentRestrictionIncidence source hsource components).AtomsHaveTwoBottomPorts := by
  unfold RawIncidence.AtomsHaveTwoBottomPorts
  intro targetAtom
  let atom := (componentRestrictionAtomNaming source components).symm targetAtom
  have hname : componentRestrictionAtomNaming source components atom =
      targetAtom :=
    (componentRestrictionAtomNaming source components).apply_symm_apply _
  calc
    ((componentRestrictionIncidence source hsource components).bottomPortsAt
        targetAtom).card =
        ((componentRestrictionIncidence source hsource components).bottomPortsAt
          (componentRestrictionAtomNaming source components atom)).card :=
      congrArg (fun targetAtom =>
        ((componentRestrictionIncidence source hsource components).bottomPortsAt
          targetAtom).card) hname.symm
    _ = 2 := by
      calc
        ((componentRestrictionIncidence source hsource components).bottomPortsAt
            (componentRestrictionAtomNaming source components atom)).card =
            Fintype.card {port // port ∈
              (componentRestrictionIncidence source hsource components).bottomPortsAt
                  (componentRestrictionAtomNaming source components atom)} :=
          (Fintype.card_coe _).symm
        _ = Fintype.card {port //
              port ∈ source.incidence.bottomPortsAt atom.1} :=
          (Fintype.card_congr
            (bottomPortFiberNaming hsource components atom)).symm
        _ = (source.incidence.bottomPortsAt atom.1).card :=
          Fintype.card_coe _
        _ = 2 := hsource.atomsHaveTwoBottomPorts atom.1

/-! ## Parent relation and acyclicity -/

/-- Parenthood between retained atoms is preserved and reflected exactly. -/
theorem parent_naming_iff
    (parent child : ComponentRestrictionAtom source components) :
    (componentRestrictionIncidence source hsource components).Parent
        (componentRestrictionAtomNaming source components parent)
        (componentRestrictionAtomNaming source components child) ↔
      source.incidence.Parent parent.1 child.1 := by
  constructor
  · rintro ⟨targetEdge, htargetVia⟩
    let edge := (componentRestrictionEdgeNaming source components).symm
      targetEdge
    have hname : componentRestrictionEdgeNaming source components edge =
        targetEdge :=
      (componentRestrictionEdgeNaming source components).apply_symm_apply _
    have hnamedVia :
        (componentRestrictionIncidence source hsource components).ParentVia
          (componentRestrictionEdgeNaming source components edge)
          (componentRestrictionAtomNaming source components parent)
          (componentRestrictionAtomNaming source components child) := by
      rw [hname]
      exact htargetVia
    exact ⟨edge.1,
      (parentVia_naming_iff hsource components edge parent child).mp
        hnamedVia⟩
  · rintro ⟨edge, hsourceVia⟩
    let retainedEdge := edgeOfEdgeAtRetainedAtom components parent edge
      .bottom hsourceVia.2.1
    refine ⟨componentRestrictionEdgeNaming source components retainedEdge, ?_⟩
    apply (parentVia_naming_iff hsource components retainedEdge parent child).mpr
    change source.incidence.ParentVia edge parent.1 child.1
    exact hsourceVia

/-- The canonical target inherits parent acyclicity from the source. -/
theorem parentAcyclic :
    (componentRestrictionIncidence source hsource components).ParentAcyclic := by
  intro targetAtom hcycle
  let atom := (componentRestrictionAtomNaming source components).symm targetAtom
  have hsourceCycle : Relation.TransGen source.incidence.Parent atom.1 atom.1 := by
    have hlift := hcycle.lift
      (fun targetAtom =>
        ((componentRestrictionAtomNaming source components).symm targetAtom).1)
      (by
        intro first second hparent
        let retainedFirst :=
          (componentRestrictionAtomNaming source components).symm first
        let retainedSecond :=
          (componentRestrictionAtomNaming source components).symm second
        have hfirst : componentRestrictionAtomNaming source components
            retainedFirst = first :=
          (componentRestrictionAtomNaming source components).apply_symm_apply _
        have hsecond : componentRestrictionAtomNaming source components
            retainedSecond = second :=
          (componentRestrictionAtomNaming source components).apply_symm_apply _
        apply (parent_naming_iff hsource components retainedFirst
          retainedSecond).mp
        rw [hfirst, hsecond]
        exact hparent)
    exact hlift
  exact hsource.parentAcyclic atom.1 hsourceCycle

/-! ## Layer well-formedness -/

/-- Incidence of retained atoms with retained lines is preserved and
reflected exactly. -/
theorem atomOnLine_naming_iff
    (atom : ComponentRestrictionAtom source components)
    (line : ComponentRestrictionLine source hsource.lineEndWellFormed
      components) :
    (componentRestrictionIncidence source hsource components).AtomOnLine
        (componentRestrictionAtomNaming source components atom)
        (componentRestrictionLineNaming source hsource components line) ↔
      source.incidence.AtomOnLine atom.1 line.1 := by
  constructor
  · rintro ⟨targetPort, htargetAtom, htargetLine⟩
    let port := (componentRestrictionPortNaming source components).symm
      targetPort
    have hname : componentRestrictionPortNaming source components port =
        targetPort :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    refine ⟨port.1, ?_, ?_⟩
    · apply (portAtom_eq_naming_iff hsource components port atom).mp
      rw [hname]
      exact htargetAtom
    · have htargetLine' :
          (componentRestrictionIncidence source hsource components).lineOfEdge
              (componentRestrictionEdgeNaming source components port.edge) =
            componentRestrictionLineNaming source hsource components line := by
        rw [← portEdge_naming hsource components port, hname]
        exact htargetLine
      rw [lineOfEdge_naming] at htargetLine'
      exact congrArg Subtype.val
        ((componentRestrictionLineNaming source hsource components).injective
          htargetLine')
  · rintro ⟨sourcePort, hsourceAtom, hsourceLine⟩
    let port := portAtRetainedAtom components atom sourcePort hsourceAtom
    refine ⟨componentRestrictionPortNaming source components port, ?_, ?_⟩
    · exact (portAtom_eq_naming_iff hsource components port atom).mpr
        hsourceAtom
    · rw [portEdge_naming, lineOfEdge_naming]
      apply congrArg (componentRestrictionLineNaming source hsource components)
      apply Subtype.ext
      exact hsourceLine

/-- The transported layer data satisfies the complete layer certificate. -/
theorem layerWellFormed :
    (componentRestrictionLayers source hsource components).WellFormed where
  parentLayersMonotone := by
    intro targetParent targetChild htargetParent
    let parent := (componentRestrictionAtomNaming source components).symm
      targetParent
    let child := (componentRestrictionAtomNaming source components).symm
      targetChild
    have hparentName : componentRestrictionAtomNaming source components parent =
        targetParent :=
      (componentRestrictionAtomNaming source components).apply_symm_apply _
    have hchildName : componentRestrictionAtomNaming source components child =
        targetChild :=
      (componentRestrictionAtomNaming source components).apply_symm_apply _
    have hsourceParent : source.incidence.Parent parent.1 child.1 :=
      (parent_naming_iff hsource components parent child).mp (by
        rw [hparentName, hchildName]
        exact htargetParent)
    have hsourceLayers := hsource.parentLayersMonotone hsourceParent
    change ((componentRestrictionLayers source hsource components).atomLayer
      targetChild).1 ≤
        ((componentRestrictionLayers source hsource components).atomLayer
          targetParent).1
    rw [← hparentName, ← hchildName]
    simpa [componentRestrictionLayers] using hsourceLayers
  atomsWithinLifespans := by
    intro targetAtom targetLine htargetOnLine
    let atom := (componentRestrictionAtomNaming source components).symm
      targetAtom
    let line := (componentRestrictionLineNaming source hsource components).symm
      targetLine
    have hatomName : componentRestrictionAtomNaming source components atom =
        targetAtom :=
      (componentRestrictionAtomNaming source components).apply_symm_apply _
    have hlineName : componentRestrictionLineNaming source hsource components
        line = targetLine :=
      (componentRestrictionLineNaming source hsource components).apply_symm_apply _
    have hsourceOnLine : source.incidence.AtomOnLine atom.1 line.1 :=
      (atomOnLine_naming_iff hsource components atom line).mp (by
        rw [hatomName, hlineName]
        exact htargetOnLine)
    have hsourceLifespan := hsource.atomsWithinLifespans hsourceOnLine
    change
      ((componentRestrictionLayers source hsource components).startLayer
        targetLine).1 ≤
          ((componentRestrictionLayers source hsource components).atomLayer
            targetAtom).1 ∧
        ((componentRestrictionLayers source hsource components).finishLayer
          targetLine).Contains
            ((componentRestrictionLayers source hsource components).atomLayer
              targetAtom)
    rw [← hatomName, ← hlineName]
    simpa [componentRestrictionLayers] using hsourceLifespan

/-! ## Initial-link well-formedness -/

/-- The transported internal initial-link data satisfies the complete initial
link certificate. -/
theorem initialLinkWellFormed :
    (componentRestrictionLinks source hsource components).WellFormed
      (componentRestrictionLayers source hsource components) where
  linkEnds_injective := by
    intro first second hpairs
    let retainedFirst := (componentRestrictionLinkNaming source components).symm
      first
    let retainedSecond := (componentRestrictionLinkNaming source components).symm
      second
    have hfirstName : componentRestrictionLinkNaming source components
        retainedFirst = first :=
      (componentRestrictionLinkNaming source components).apply_symm_apply _
    have hsecondName : componentRestrictionLinkNaming source components
        retainedSecond = second :=
      (componentRestrictionLinkNaming source components).apply_symm_apply _
    have hmapped : Sym2.map (bottomEndNaming hsource components)
          retainedFirst.linkEnds =
        Sym2.map (bottomEndNaming hsource components)
          retainedSecond.linkEnds := by
      simpa [componentRestrictionLinks, hfirstName, hsecondName] using hpairs
    have hretainedPairs : retainedFirst.linkEnds = retainedSecond.linkEnds :=
      Sym2.map.injective (bottomEndNaming hsource components).injective hmapped
    have hsourcePairs : source.links.linkEnds retainedFirst.1 =
        source.links.linkEnds retainedSecond.1 := by
      have := congrArg
        (Sym2.map (fun endEdge : ComponentRestrictionBottomEnd source
          components => endEdge.1)) hretainedPairs
      simpa using this
    have hsourceLink : retainedFirst.1 = retainedSecond.1 :=
      hsource.initialLinkWellFormed.linkEnds_injective hsourcePairs
    have hretainedLink : retainedFirst = retainedSecond :=
      Subtype.ext hsourceLink
    exact hfirstName.symm.trans
      ((congrArg (componentRestrictionLinkNaming source components)
        hretainedLink).trans hsecondName)
  ellLo_eq_one := by
    intro targetLink
    let retained := (componentRestrictionLinkNaming source components).symm
      targetLink
    change source.layers.bounds.ellLo = 1
    exact hsource.initialLinkWellFormed.ellLo_eq_one retained.1
  endpoints_start_at_one := by
    intro targetLink targetEnd htargetIncident
    let retainedLink := (componentRestrictionLinkNaming source components).symm
      targetLink
    have hlinkName : componentRestrictionLinkNaming source components
        retainedLink = targetLink :=
      (componentRestrictionLinkNaming source components).apply_symm_apply _
    have htargetMem : targetEnd ∈
        Sym2.map (bottomEndNaming hsource components)
          retainedLink.linkEnds := by
      simpa [InitialLinkData.EndIncident, componentRestrictionLinks,
        hlinkName] using htargetIncident
    rcases Sym2.mem_map.mp htargetMem with
      ⟨retainedEnd, hretainedMem, hEndName⟩
    have hsourceMem : retainedEnd.1 ∈
        source.links.linkEnds retainedLink.1 := by
      have hmapped : retainedEnd.1 ∈
          Sym2.map (fun endEdge : ComponentRestrictionBottomEnd source
            components => endEdge.1) retainedLink.linkEnds :=
        Sym2.mem_map.mpr ⟨retainedEnd, hretainedMem, rfl⟩
      simpa using hmapped
    have hsourceStart :=
      hsource.initialLinkWellFormed.endpoints_start_at_one retainedLink.1
        retainedEnd.1 hsourceMem
    unfold InitialLinkData.BottomEndStartsAtOne
    unfold LayerData.startLayerOfBottomEnd
    rw [← hEndName]
    rw [bottomEndNaming_edge, lineOfEdge_naming]
    change (source.layers.startLayer
      (source.incidence.lineOfEdge retainedEnd.1.1)).1 = 1 at hsourceStart
    change (source.layers.startLayer
      ((componentRestrictionLineNaming source hsource components).symm
        (componentRestrictionLineNaming source hsource components
          (ComponentRestrictionEdge.line hsource
            ⟨retainedEnd.1.1,
              (source.mem_edgesInMoleculeComponents_iff components
                retainedEnd.1.1).mpr retainedEnd.2⟩))).1).1 = 1
    rw [Equiv.symm_apply_apply]
    change (source.layers.startLayer
      (source.incidence.lineOfEdge retainedEnd.1.1)).1 = 1
    exact hsourceStart

/-! ## Exact final assembly boundary -/

/-- After the independently proved incidence, layer, and link subcertificates,
the only remaining field is the exact oriented line-path certificate. -/
abbrev CanonicalRestrictionLinePathWellFormed : Prop :=
  (componentRestrictionIncidence source hsource components).LinePathWellFormed

/-- Full canonical well-formedness is equivalent to the single remaining
line-path certificate; no additional closure premise is hidden here. -/
theorem canonicalRestrictionWellFormed_iff_linePathWellFormed :
    CanonicalRestrictionWellFormed hsource components ↔
      CanonicalRestrictionLinePathWellFormed hsource components := by
  constructor
  · intro htarget
    exact htarget.linePathWellFormed
  · intro hpath
    exact
      { linePathWellFormed := hpath
        atomsHaveTwoTopPorts := atomsHaveTwoTopPorts hsource components
        atomsHaveTwoBottomPorts := atomsHaveTwoBottomPorts hsource components
        parentAcyclic := parentAcyclic hsource components
        layerWellFormed := layerWellFormed hsource components
        initialLinkWellFormed := initialLinkWellFormed hsource components }

/-- The exact component-restriction realization follows from the sole
remaining line-path certificate. -/
def realizationOfLinePathWellFormed
    (hpath : CanonicalRestrictionLinePathWellFormed hsource components) :
    ComponentRestrictionRealization source
      (componentRestrictionData source hsource components) components :=
  realizationOfWellFormed hsource components
    ((canonicalRestrictionWellFormed_iff_linePathWellFormed hsource components).mpr
      hpath)

/-! ## Unconditional canonical restriction -/

/-- A restriction to any finite family of complete molecule components
inherits the full ordinary molecule well-formedness certificate. -/
theorem canonicalRestrictionWellFormed :
    CanonicalRestrictionWellFormed hsource components :=
  (canonicalRestrictionWellFormed_iff_linePathWellFormed hsource components).mpr
    (ComponentRestrictionLinePathConstruction.linePathWellFormed
      hsource components)

/-- The canonical complete-component restriction is an exact unconditional
realization of the carrier interface from `ComponentRestriction.lean`. -/
def canonicalRestrictionRealization :
    ComponentRestrictionRealization source
      (componentRestrictionData source hsource components) components :=
  realizationOfWellFormed hsource components
    (canonicalRestrictionWellFormed hsource components)

/-- Proposition-valued existence of the canonical component restriction. -/
theorem realizesCanonicalRestriction :
    RealizesMoleculeComponentRestriction source
      (componentRestrictionData source hsource components) components :=
  ⟨canonicalRestrictionRealization hsource components⟩

end ComponentRestrictionConstruction

end


end Boltzmann.Molecule
