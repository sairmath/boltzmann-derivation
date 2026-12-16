module

public import Boltzmann.Molecule.ComponentRestrictionConstruction

/-!
# Line-path well-formedness of canonical component restrictions

Restricting a well-formed molecule to arbitrary complete molecule components
preserves the complete particle-line path certificate.  Whole-component
selection is essential: it retains every port of a retained edge and every
edge and atom of a retained particle line.  Empty one-edge lines are retained
by the line and edge carriers and remain in the empty-line branch.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ComponentRestrictionLinePathConstruction

variable {source : MoleculeData} (hsource : source.WellFormed)
  (components : Finset source.incidence.MoleculeComponent)

private abbrev targetIncidence : RawIncidence :=
  componentRestrictionIncidence source hsource components

private theorem finset_card_eq_of_mem_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (sourceSet : Finset α) (targetSet : Finset β)
    (equiv : {x // x ∈ sourceSet} ≃ {y // y ∈ targetSet}) :
    targetSet.card = sourceSet.card := by
  calc
    targetSet.card = Fintype.card {y // y ∈ targetSet} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card {x // x ∈ sourceSet} :=
      (Fintype.card_congr equiv).symm
    _ = sourceSet.card := Fintype.card_coe _

/-! ## Closure and exact port fibers -/

/-- Every edge owned by a retained line belongs to its selected complete
component. -/
def edgeOfRetainedLine
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components)
    (edge : source.incidence.Edge)
    (howner : source.incidence.lineOfEdge edge = line.1) :
    ComponentRestrictionEdge source components := by
  refine ⟨edge, ?_⟩
  rw [source.mem_edgesInMoleculeComponents_iff]
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [source.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    hsource.linePathWellFormed line.1 edge howner]
  exact (source.mem_linesInMoleculeComponents_iff
    hsource.lineEndWellFormed components line.1).mp line.2

/-- Every port of a retained edge is retained. -/
def portOfRetainedEdge
    (edge : ComponentRestrictionEdge source components)
    (port : source.incidence.Port)
    (hportEdge : source.incidence.portEdge port = edge.1) :
    ComponentRestrictionPort source components := by
  refine ⟨port, ?_⟩
  rw [source.mem_portsInMoleculeComponents_iff]
  unfold MoleculeData.PortInMoleculeComponents
  rw [hportEdge]
  exact (source.mem_edgesInMoleculeComponents_iff components edge.1).mp edge.2

/-- Exact equivalence of the port fibers of a retained edge. -/
def portFiberNaming (edge : ComponentRestrictionEdge source components) :
    {port // port ∈ source.incidence.portsOfEdge edge.1} ≃
      {port // port ∈ (targetIncidence hsource components).portsOfEdge
        (componentRestrictionEdgeNaming source components edge)} where
  toFun port := by
    have hsourcePort :=
      (source.incidence.mem_portsOfEdge edge.1 port.1).mp port.2
    let retained := portOfRetainedEdge components edge port.1 hsourcePort
    refine ⟨componentRestrictionPortNaming source components retained, ?_⟩
    apply ((targetIncidence hsource components).mem_portsOfEdge _ _).mpr
    exact (ComponentRestrictionConstruction.portEdge_eq_naming_iff
      hsource components retained edge).mpr hsourcePort
  invFun targetPort := by
    let retained := (componentRestrictionPortNaming source components).symm
      targetPort.1
    have hname : componentRestrictionPortNaming source components retained =
        targetPort.1 :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    have htargetPort := ((targetIncidence hsource components).mem_portsOfEdge
      (componentRestrictionEdgeNaming source components edge)
      targetPort.1).mp targetPort.2
    refine ⟨retained.1, ?_⟩
    apply (source.incidence.mem_portsOfEdge edge.1 retained.1).mpr
    apply (ComponentRestrictionConstruction.portEdge_eq_naming_iff
      hsource components retained edge).mp
    rw [hname]
    exact htargetPort
  left_inv port := by
    apply Subtype.ext
    change
      ((componentRestrictionPortNaming source components).symm
        (componentRestrictionPortNaming source components
          (portOfRetainedEdge components edge port.1 _))).1 = port.1
    rw [(componentRestrictionPortNaming source components).symm_apply_apply]
    rfl
  right_inv targetPort := by
    apply Subtype.ext
    exact (componentRestrictionPortNaming source components).apply_symm_apply
      targetPort.1

/-- Exact equivalence of one side-resolved port fiber of a retained edge. -/
def portSideFiberNaming (edge : ComponentRestrictionEdge source components)
    (side : Side) :
    {port // port ∈ source.incidence.portsOfEdgeOnSide edge.1 side} ≃
      {port // port ∈ (targetIncidence hsource components).portsOfEdgeOnSide
        (componentRestrictionEdgeNaming source components edge) side} where
  toFun port := by
    have hsourcePort :=
      (source.incidence.mem_portsOfEdgeOnSide edge.1 side port.1).mp port.2
    let retained := portOfRetainedEdge components edge port.1 hsourcePort.1
    refine ⟨componentRestrictionPortNaming source components retained, ?_⟩
    apply ((targetIncidence hsource components).mem_portsOfEdgeOnSide
      (componentRestrictionEdgeNaming source components edge) side _).mpr
    exact ⟨(ComponentRestrictionConstruction.portEdge_eq_naming_iff
        hsource components retained edge).mpr hsourcePort.1,
      (ComponentRestrictionConstruction.portSide_naming
        hsource components retained).trans hsourcePort.2⟩
  invFun targetPort := by
    let retained := (componentRestrictionPortNaming source components).symm
      targetPort.1
    have hname : componentRestrictionPortNaming source components retained =
        targetPort.1 :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    have htargetPort :=
      ((targetIncidence hsource components).mem_portsOfEdgeOnSide
        (componentRestrictionEdgeNaming source components edge) side
        targetPort.1).mp targetPort.2
    refine ⟨retained.1, ?_⟩
    apply (source.incidence.mem_portsOfEdgeOnSide edge.1 side retained.1).mpr
    refine ⟨?_, ?_⟩
    · apply (ComponentRestrictionConstruction.portEdge_eq_naming_iff
        hsource components retained edge).mp
      rw [hname]
      exact htargetPort.1
    · have hside := ComponentRestrictionConstruction.portSide_naming
        hsource components retained
      rw [hname] at hside
      exact hside.symm.trans htargetPort.2
  left_inv port := by
    apply Subtype.ext
    change
      ((componentRestrictionPortNaming source components).symm
        (componentRestrictionPortNaming source components
          (portOfRetainedEdge components edge port.1 _))).1 = port.1
    rw [(componentRestrictionPortNaming source components).symm_apply_apply]
    rfl
  right_inv targetPort := by
    apply Subtype.ext
    exact (componentRestrictionPortNaming source components).apply_symm_apply
      targetPort.1

theorem portsOfEdge_card_naming
    (edge : ComponentRestrictionEdge source components) :
    ((targetIncidence hsource components).portsOfEdge
      (componentRestrictionEdgeNaming source components edge)).card =
        (source.incidence.portsOfEdge edge.1).card :=
  finset_card_eq_of_mem_equiv _ _ (portFiberNaming hsource components edge)

theorem portsOfEdgeOnSide_card_naming
    (edge : ComponentRestrictionEdge source components) (side : Side) :
    ((targetIncidence hsource components).portsOfEdgeOnSide
      (componentRestrictionEdgeNaming source components edge) side).card =
        (source.incidence.portsOfEdgeOnSide edge.1 side).card :=
  finset_card_eq_of_mem_equiv _ _
    (portSideFiberNaming hsource components edge side)

/-! ## Edge arities and orientation -/

theorem bondOrientation :
    (targetIncidence hsource components).BondOrientationWellFormed := by
  constructor
  · intro targetEdge hbond
    let edge := (componentRestrictionEdgeNaming source components).symm
      targetEdge
    have hname : componentRestrictionEdgeNaming source components edge =
        targetEdge :=
      (componentRestrictionEdgeNaming source components).apply_symm_apply _
    have hsourceForm := ComponentRestrictionConstruction.edgeForm_naming
      hsource components edge
    rw [hname] at hsourceForm
    have hsourceBond : source.incidence.edgeForm edge.1 = .bond :=
      hsourceForm.symm.trans hbond
    calc
      ((targetIncidence hsource components).portsOfEdgeOnSide
          targetEdge .bottom).card =
        ((targetIncidence hsource components).portsOfEdgeOnSide
          (componentRestrictionEdgeNaming source components edge)
          .bottom).card :=
        congrArg (fun targetEdge : (targetIncidence hsource components).Edge =>
          ((targetIncidence hsource components).portsOfEdgeOnSide
            targetEdge .bottom).card) hname.symm
      _ = (source.incidence.portsOfEdgeOnSide edge.1 .bottom).card :=
        portsOfEdgeOnSide_card_naming hsource components edge .bottom
      _ = 1 := hsource.bondOrientation.bottomPort_card edge.1 hsourceBond
  · intro targetEdge hbond
    let edge := (componentRestrictionEdgeNaming source components).symm
      targetEdge
    have hname : componentRestrictionEdgeNaming source components edge =
        targetEdge :=
      (componentRestrictionEdgeNaming source components).apply_symm_apply _
    have hsourceForm := ComponentRestrictionConstruction.edgeForm_naming
      hsource components edge
    rw [hname] at hsourceForm
    have hsourceBond : source.incidence.edgeForm edge.1 = .bond :=
      hsourceForm.symm.trans hbond
    calc
      ((targetIncidence hsource components).portsOfEdgeOnSide
          targetEdge .top).card =
        ((targetIncidence hsource components).portsOfEdgeOnSide
          (componentRestrictionEdgeNaming source components edge) .top).card :=
        congrArg (fun targetEdge : (targetIncidence hsource components).Edge =>
          ((targetIncidence hsource components).portsOfEdgeOnSide
            targetEdge .top).card) hname.symm
      _ = (source.incidence.portsOfEdgeOnSide edge.1 .top).card :=
        portsOfEdgeOnSide_card_naming hsource components edge .top
      _ = 1 := hsource.bondOrientation.topPort_card edge.1 hsourceBond

theorem nonemptyEndArity :
    (targetIncidence hsource components).NonemptyEndsHaveOnePort := by
  intro targetEdge status hform
  let edge := (componentRestrictionEdgeNaming source components).symm
    targetEdge
  have hname : componentRestrictionEdgeNaming source components edge =
      targetEdge :=
    (componentRestrictionEdgeNaming source components).apply_symm_apply _
  have hsourceForm := ComponentRestrictionConstruction.edgeForm_naming
    hsource components edge
  rw [hname] at hsourceForm
  have hsourceEnd : source.incidence.edgeForm edge.1 = .nonemptyEnd status :=
    hsourceForm.symm.trans hform
  calc
    ((targetIncidence hsource components).portsOfEdge targetEdge).card =
      ((targetIncidence hsource components).portsOfEdge
        (componentRestrictionEdgeNaming source components edge)).card :=
      congrArg (fun targetEdge : (targetIncidence hsource components).Edge =>
        ((targetIncidence hsource components).portsOfEdge targetEdge).card)
        hname.symm
    _ = (source.incidence.portsOfEdge edge.1).card :=
      portsOfEdge_card_naming hsource components edge
    _ = 1 := hsource.nonemptyEndsHaveOnePort edge.1 status hsourceEnd

theorem emptyEndArity :
    (targetIncidence hsource components).EmptyEndsHaveNoPorts := by
  intro targetEdge hform
  let edge := (componentRestrictionEdgeNaming source components).symm
    targetEdge
  have hname : componentRestrictionEdgeNaming source components edge =
      targetEdge :=
    (componentRestrictionEdgeNaming source components).apply_symm_apply _
  have hsourceForm := ComponentRestrictionConstruction.edgeForm_naming
    hsource components edge
  rw [hname] at hsourceForm
  have hsourceEnd : source.incidence.edgeForm edge.1 = .emptyEnd :=
    hsourceForm.symm.trans hform
  calc
    ((targetIncidence hsource components).portsOfEdge targetEdge).card =
      ((targetIncidence hsource components).portsOfEdge
        (componentRestrictionEdgeNaming source components edge)).card :=
      congrArg (fun targetEdge : (targetIncidence hsource components).Edge =>
        ((targetIncidence hsource components).portsOfEdge targetEdge).card)
        hname.symm
    _ = (source.incidence.portsOfEdge edge.1).card :=
      portsOfEdge_card_naming hsource components edge
    _ = 0 := hsource.emptyEndsHaveNoPorts edge.1 hsourceEnd

/-! ## Exact line-end fibers -/

theorem lineOfEdge_naming_iff
    (edge : ComponentRestrictionEdge source components)
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components) :
    (targetIncidence hsource components).lineOfEdge
        (componentRestrictionEdgeNaming source components edge) =
          componentRestrictionLineNaming source hsource components line ↔
      source.incidence.lineOfEdge edge.1 = line.1 := by
  rw [ComponentRestrictionConstruction.lineOfEdge_naming]
  constructor
  · intro h
    exact congrArg Subtype.val
      ((componentRestrictionLineNaming source hsource components).injective h)
  · intro h
    apply congrArg (componentRestrictionLineNaming source hsource components)
    exact Subtype.ext h

def bottomEndFiberNaming
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components) :
    {edge // edge ∈ source.incidence.bottomEndsOfLine line.1} ≃
      {edge // edge ∈ (targetIncidence hsource components).bottomEndsOfLine
        (componentRestrictionLineNaming source hsource components line)} where
  toFun sourceEdge := by
    have hsourceEdge :=
      (source.incidence.mem_bottomEndsOfLine line.1 sourceEdge.1).mp
        sourceEdge.2
    let retained := edgeOfRetainedLine hsource components line sourceEdge.1
      hsourceEdge.2
    refine ⟨componentRestrictionEdgeNaming source components retained, ?_⟩
    apply ((targetIncidence hsource components).mem_bottomEndsOfLine
      (componentRestrictionLineNaming source hsource components line) _).mpr
    exact ⟨(ComponentRestrictionConstruction.isBottomEnd_naming_iff
        hsource components retained).mpr hsourceEdge.1,
      (lineOfEdge_naming_iff hsource components retained line).mpr
        hsourceEdge.2⟩
  invFun targetEdge := by
    let retained := (componentRestrictionEdgeNaming source components).symm
      targetEdge.1
    have hname : componentRestrictionEdgeNaming source components retained =
        targetEdge.1 :=
      (componentRestrictionEdgeNaming source components).apply_symm_apply _
    have htargetEdge :=
      ((targetIncidence hsource components).mem_bottomEndsOfLine
        (componentRestrictionLineNaming source hsource components line)
        targetEdge.1).mp targetEdge.2
    refine ⟨retained.1, ?_⟩
    apply (source.incidence.mem_bottomEndsOfLine line.1 retained.1).mpr
    refine ⟨?_, ?_⟩
    · apply (ComponentRestrictionConstruction.isBottomEnd_naming_iff
        hsource components retained).mp
      rw [hname]
      exact htargetEdge.1
    · apply (lineOfEdge_naming_iff hsource components retained line).mp
      rw [hname]
      exact htargetEdge.2
  left_inv sourceEdge := by
    apply Subtype.ext
    change
      ((componentRestrictionEdgeNaming source components).symm
        (componentRestrictionEdgeNaming source components
          (edgeOfRetainedLine hsource components line sourceEdge.1 _))).1 =
        sourceEdge.1
    rw [(componentRestrictionEdgeNaming source components).symm_apply_apply]
    rfl
  right_inv targetEdge := by
    apply Subtype.ext
    exact (componentRestrictionEdgeNaming source components).apply_symm_apply
      targetEdge.1

def topEndFiberNaming
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components) :
    {edge // edge ∈ source.incidence.topEndsOfLine line.1} ≃
      {edge // edge ∈ (targetIncidence hsource components).topEndsOfLine
        (componentRestrictionLineNaming source hsource components line)} where
  toFun sourceEdge := by
    have hsourceEdge :=
      (source.incidence.mem_topEndsOfLine line.1 sourceEdge.1).mp sourceEdge.2
    let retained := edgeOfRetainedLine hsource components line sourceEdge.1
      hsourceEdge.2
    refine ⟨componentRestrictionEdgeNaming source components retained, ?_⟩
    apply ((targetIncidence hsource components).mem_topEndsOfLine
      (componentRestrictionLineNaming source hsource components line) _).mpr
    exact ⟨(ComponentRestrictionConstruction.isTopEnd_naming_iff
        hsource components retained).mpr hsourceEdge.1,
      (lineOfEdge_naming_iff hsource components retained line).mpr
        hsourceEdge.2⟩
  invFun targetEdge := by
    let retained := (componentRestrictionEdgeNaming source components).symm
      targetEdge.1
    have hname : componentRestrictionEdgeNaming source components retained =
        targetEdge.1 :=
      (componentRestrictionEdgeNaming source components).apply_symm_apply _
    have htargetEdge :=
      ((targetIncidence hsource components).mem_topEndsOfLine
        (componentRestrictionLineNaming source hsource components line)
        targetEdge.1).mp targetEdge.2
    refine ⟨retained.1, ?_⟩
    apply (source.incidence.mem_topEndsOfLine line.1 retained.1).mpr
    refine ⟨?_, ?_⟩
    · apply (ComponentRestrictionConstruction.isTopEnd_naming_iff
        hsource components retained).mp
      rw [hname]
      exact htargetEdge.1
    · apply (lineOfEdge_naming_iff hsource components retained line).mp
      rw [hname]
      exact htargetEdge.2
  left_inv sourceEdge := by
    apply Subtype.ext
    change
      ((componentRestrictionEdgeNaming source components).symm
        (componentRestrictionEdgeNaming source components
          (edgeOfRetainedLine hsource components line sourceEdge.1 _))).1 =
        sourceEdge.1
    rw [(componentRestrictionEdgeNaming source components).symm_apply_apply]
    rfl
  right_inv targetEdge := by
    apply Subtype.ext
    exact (componentRestrictionEdgeNaming source components).apply_symm_apply
      targetEdge.1

theorem lineEndWellFormed :
    (targetIncidence hsource components).LineEndWellFormed where
  bottomEnd_card targetLine := by
    let line := (componentRestrictionLineNaming source hsource components).symm
      targetLine
    have hname : componentRestrictionLineNaming source hsource components line =
        targetLine :=
      (componentRestrictionLineNaming source hsource components)
        |>.apply_symm_apply _
    calc
      ((targetIncidence hsource components).bottomEndsOfLine targetLine).card =
          ((targetIncidence hsource components).bottomEndsOfLine
            (componentRestrictionLineNaming source hsource components line)).card :=
        congrArg (fun targetLine : (targetIncidence hsource components).Line =>
          ((targetIncidence hsource components).bottomEndsOfLine
            targetLine).card) hname.symm
      _ = (source.incidence.bottomEndsOfLine line.1).card :=
        finset_card_eq_of_mem_equiv _ _
          (bottomEndFiberNaming hsource components line)
      _ = 1 := hsource.lineEndWellFormed.bottomEnd_card line.1
  topEnd_card targetLine := by
    let line := (componentRestrictionLineNaming source hsource components).symm
      targetLine
    have hname : componentRestrictionLineNaming source hsource components line =
        targetLine :=
      (componentRestrictionLineNaming source hsource components)
        |>.apply_symm_apply _
    calc
      ((targetIncidence hsource components).topEndsOfLine targetLine).card =
          ((targetIncidence hsource components).topEndsOfLine
            (componentRestrictionLineNaming source hsource components line)).card :=
        congrArg (fun targetLine : (targetIncidence hsource components).Line =>
          ((targetIncidence hsource components).topEndsOfLine targetLine).card)
            hname.symm
      _ = (source.incidence.topEndsOfLine line.1).card :=
        finset_card_eq_of_mem_equiv _ _
          (topEndFiberNaming hsource components line)
      _ = 1 := hsource.lineEndWellFormed.topEnd_card line.1

theorem bottomEndOf_naming
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components) :
    (lineEndWellFormed hsource components).bottomEndOf
        (componentRestrictionLineNaming source hsource components line) =
      ComponentRestrictionConstruction.bottomEndNaming hsource components
        (line.bottomEnd hsource) := by
  let candidate := ComponentRestrictionConstruction.bottomEndNaming
    hsource components (line.bottomEnd hsource)
  have howner : (targetIncidence hsource components).lineOfEdge candidate.1 =
      componentRestrictionLineNaming source hsource components line := by
    rw [ComponentRestrictionConstruction.bottomEndNaming_edge,
      ComponentRestrictionConstruction.lineOfEdge_naming]
    apply congrArg (componentRestrictionLineNaming source hsource components)
    apply Subtype.ext
    exact hsource.lineEndWellFormed.lineOfEdge_bottomEndOf line.1
  have hchosen :=
    (lineEndWellFormed hsource components).bottomEndOf_lineOfEdge candidate
  rw [howner] at hchosen
  exact hchosen

theorem topEndOf_naming
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components) :
    (lineEndWellFormed hsource components).topEndOf
        (componentRestrictionLineNaming source hsource components line) =
      ComponentRestrictionConstruction.topEndNaming hsource components
        (line.topEnd hsource) := by
  let candidate := ComponentRestrictionConstruction.topEndNaming
    hsource components (line.topEnd hsource)
  have howner : (targetIncidence hsource components).lineOfEdge candidate.1 =
      componentRestrictionLineNaming source hsource components line := by
    rw [ComponentRestrictionConstruction.topEndNaming_edge,
      ComponentRestrictionConstruction.lineOfEdge_naming]
    apply congrArg (componentRestrictionLineNaming source hsource components)
    apply Subtype.ext
    exact hsource.lineEndWellFormed.lineOfEdge_topEndOf line.1
  have hchosen :=
    (lineEndWellFormed hsource components).topEndOf_lineOfEdge candidate
  rw [howner] at hchosen
  exact hchosen

/-! ## Exact traversal transport -/

private def mapTraversalAux
    {incoming top : source.incidence.Edge} {atom : source.incidence.Atom}
    (walk : source.incidence.LineTraversal incoming atom top) :
    (hincoming : incoming ∈ source.edgesInMoleculeComponents components) →
    (hatom : atom ∈ source.atomsInMoleculeComponents components) →
    (htop : top ∈ source.edgesInMoleculeComponents components) →
    (targetIncidence hsource components).LineTraversal
      (componentRestrictionEdgeNaming source components ⟨incoming, hincoming⟩)
      (componentRestrictionAtomNaming source components ⟨atom, hatom⟩)
      (componentRestrictionEdgeNaming source components ⟨top, htop⟩) := by
  induction walk with
  | finish serial =>
      intro hincoming hatom htop
      exact .finish
        ((ComponentRestrictionConstruction.serialAt_naming_iff
          hsource components ⟨_, hatom⟩ ⟨_, hincoming⟩ ⟨_, htop⟩).mpr serial)
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro hincoming hatom htop
      let retainedIncoming : ComponentRestrictionEdge source components :=
        ⟨incoming, hincoming⟩
      let retainedChild : ComponentRestrictionAtom source components :=
        ⟨child, hatom⟩
      have hsame : source.incidence.SameMoleculeComponent incoming bond :=
        Relation.EqvGen.rel _ _
          ⟨child, .bottom, .top, serial.1, serial.2.1⟩
      let retainedBond : ComponentRestrictionEdge source components :=
        retainedIncoming.ofSameMoleculeComponent bond hsame
      let retainedParent : ComponentRestrictionAtom source components :=
        ComponentRestrictionAtom.ofEdgeAt retainedBond parent .bottom
          parentVia.2.1
      exact .step
        ((ComponentRestrictionConstruction.serialAt_naming_iff
          hsource components retainedChild retainedIncoming retainedBond).mpr
            serial)
        ((ComponentRestrictionConstruction.parentVia_naming_iff
          hsource components retainedBond retainedParent retainedChild).mpr
            parentVia)
        (ih retainedBond.2 retainedParent.2 htop)

def mapTraversal
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1) :
    (targetIncidence hsource components).LineTraversal
      (componentRestrictionEdgeNaming source components incoming)
      (componentRestrictionAtomNaming source components atom)
      (componentRestrictionEdgeNaming source components top) :=
  mapTraversalAux hsource components walk incoming.2 atom.2 top.2

private theorem mapTraversalAux_edges
    {incoming top : source.incidence.Edge} {atom : source.incidence.Atom}
    (walk : source.incidence.LineTraversal incoming atom top)
    (hincoming : incoming ∈ source.edgesInMoleculeComponents components)
    (hatom : atom ∈ source.atomsInMoleculeComponents components)
    (htop : top ∈ source.edgesInMoleculeComponents components) :
    (mapTraversalAux hsource components walk hincoming hatom htop).edges.map
        (fun edge =>
          ((componentRestrictionEdgeNaming source components).symm edge).1) =
      walk.edges := by
  induction walk with
  | finish serial =>
      simp only [targetIncidence, componentRestrictionIncidence,
        mapTraversalAux, RawIncidence.LineTraversal.edges,
        List.map_cons, List.map_nil]
      congr 1
      · exact congrArg Subtype.val
          ((componentRestrictionEdgeNaming source components).symm_apply_apply
            ⟨_, hincoming⟩)
      · exact congrArg (fun edge => [edge]) (congrArg Subtype.val
          ((componentRestrictionEdgeNaming source components).symm_apply_apply
            ⟨_, htop⟩))
  | step serial parentVia rest ih =>
      simp only [targetIncidence, componentRestrictionIncidence,
        mapTraversalAux, RawIncidence.LineTraversal.edges,
        List.map_cons]
      congr 1
      · exact congrArg Subtype.val
          ((componentRestrictionEdgeNaming source components).symm_apply_apply
            ⟨_, hincoming⟩)
      · exact ih _ _ _

theorem mapTraversal_edges
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1) :
    (mapTraversal hsource components walk).edges.map
        (fun edge =>
          ((componentRestrictionEdgeNaming source components).symm edge).1) =
      walk.edges :=
  mapTraversalAux_edges hsource components walk incoming.2 atom.2 top.2

private theorem mapTraversalAux_atoms
    {incoming top : source.incidence.Edge} {atom : source.incidence.Atom}
    (walk : source.incidence.LineTraversal incoming atom top)
    (hincoming : incoming ∈ source.edgesInMoleculeComponents components)
    (hatom : atom ∈ source.atomsInMoleculeComponents components)
    (htop : top ∈ source.edgesInMoleculeComponents components) :
    (mapTraversalAux hsource components walk hincoming hatom htop).atoms.map
        (fun targetAtom =>
          ((componentRestrictionAtomNaming source components).symm
            targetAtom).1) =
      walk.atoms := by
  induction walk with
  | finish serial =>
      simp only [targetIncidence, componentRestrictionIncidence,
        mapTraversalAux, RawIncidence.LineTraversal.atoms,
        List.map_cons, List.map_nil]
      congr 1
      exact congrArg Subtype.val
        ((componentRestrictionAtomNaming source components).symm_apply_apply
          ⟨_, hatom⟩)
  | step serial parentVia rest ih =>
      simp only [targetIncidence, componentRestrictionIncidence,
        mapTraversalAux, RawIncidence.LineTraversal.atoms,
        List.map_cons]
      congr 1
      · exact congrArg Subtype.val
          ((componentRestrictionAtomNaming source components).symm_apply_apply
            ⟨_, hatom⟩)
      · exact ih _ _ _

theorem mapTraversal_atoms
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1) :
    (mapTraversal hsource components walk).atoms.map
        (fun targetAtom =>
          ((componentRestrictionAtomNaming source components).symm
            targetAtom).1) =
      walk.atoms :=
  mapTraversalAux_atoms hsource components walk incoming.2 atom.2 top.2

theorem mapTraversal_toFinset_eq_edgesOfLine
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components)
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1)
    (hexact : walk.edges.toFinset = source.incidence.edgesOfLine line.1) :
    (mapTraversal hsource components walk).edges.toFinset =
      (targetIncidence hsource components).edgesOfLine
        (componentRestrictionLineNaming source hsource components line) := by
  classical
  ext targetEdge
  let sourceEdge := (componentRestrictionEdgeNaming source components).symm
    targetEdge
  let forgetSource : (targetIncidence hsource components).Edge →
      source.incidence.Edge :=
    fun edge =>
      ((componentRestrictionEdgeNaming source components).symm edge).1
  have hforgetInjective : Function.Injective forgetSource := by
    intro first second heq
    apply (componentRestrictionEdgeNaming source components).symm.injective
    apply Subtype.ext
    exact heq
  have hmemWalk :
      targetEdge ∈ (mapTraversal hsource components walk).edges ↔
        sourceEdge.1 ∈ walk.edges := by
    have hmap := mapTraversal_edges hsource components walk
    have hinjective := List.mem_map_of_injective hforgetInjective
      (a := targetEdge) (l := (mapTraversal hsource components walk).edges)
    change targetEdge ∈ (mapTraversal hsource components walk).edges ↔
      forgetSource targetEdge ∈ walk.edges
    rw [← hmap]
    exact hinjective.symm
  have howner :
      (targetIncidence hsource components).lineOfEdge targetEdge =
          componentRestrictionLineNaming source hsource components line ↔
        source.incidence.lineOfEdge sourceEdge.1 = line.1 := by
    rw [← (componentRestrictionEdgeNaming source components).apply_symm_apply
      targetEdge]
    exact lineOfEdge_naming_iff hsource components sourceEdge line
  simp only [List.mem_toFinset,
    (targetIncidence hsource components).mem_edgesOfLine,
    hmemWalk, howner]
  rw [← List.mem_toFinset, hexact, source.incidence.mem_edgesOfLine]

private theorem retainedStartAtom_mem
    (incoming : ComponentRestrictionEdge source components)
    {top : source.incidence.Edge} {atom : source.incidence.Atom}
    (walk : source.incidence.LineTraversal incoming.1 atom top) :
    atom ∈ source.atomsInMoleculeComponents components := by
  cases walk with
  | finish serial =>
      exact (ComponentRestrictionAtom.ofEdgeAt incoming atom .bottom
        serial.1).2
  | step serial _ _ =>
      exact (ComponentRestrictionAtom.ofEdgeAt incoming atom .bottom
        serial.1).2

/-! ## Exact path alternatives -/

private theorem edgesOfLine_eq_singleton_naming
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components)
    (sourceEdge : source.incidence.Edge)
    (howner : source.incidence.lineOfEdge sourceEdge = line.1)
    (hsourceSingleton : source.incidence.edgesOfLine line.1 = {sourceEdge}) :
    (targetIncidence hsource components).edgesOfLine
        (componentRestrictionLineNaming source hsource components line) =
      {componentRestrictionEdgeNaming source components
        (edgeOfRetainedLine hsource components line sourceEdge howner)} := by
  classical
  ext targetEdge
  let retained := (componentRestrictionEdgeNaming source components).symm
    targetEdge
  have hname : componentRestrictionEdgeNaming source components retained =
      targetEdge :=
    (componentRestrictionEdgeNaming source components).apply_symm_apply _
  have hownerIff :
      targetEdge ∈ (targetIncidence hsource components).edgesOfLine
          (componentRestrictionLineNaming source hsource components line) ↔
        retained.1 ∈ source.incidence.edgesOfLine line.1 := by
    rw [(targetIncidence hsource components).mem_edgesOfLine,
      source.incidence.mem_edgesOfLine]
    rw [← hname]
    exact lineOfEdge_naming_iff hsource components retained line
  rw [hownerIff, hsourceSingleton]
  constructor
  · intro hedge
    apply Finset.mem_singleton.mpr
    have hretained : retained =
        edgeOfRetainedLine hsource components line sourceEdge howner := by
      apply Subtype.ext
      exact Finset.mem_singleton.mp hedge
    exact hname.symm.trans (congrArg
      (componentRestrictionEdgeNaming source components) hretained)
  · intro hedge
    have hedgeEq := Finset.mem_singleton.mp hedge
    have hretained :=
      (componentRestrictionEdgeNaming source components).injective
        (hname.trans hedgeEq)
    exact Finset.mem_singleton.mpr (congrArg Subtype.val hretained)

private theorem formsPath_named
    (line : ComponentRestrictionLine source
      hsource.lineEndWellFormed components) :
    (targetIncidence hsource components).FormsOrientedLinePath
      (lineEndWellFormed hsource components)
      (componentRestrictionLineNaming source hsource components line) := by
  let sourceBottom := line.bottomEnd hsource
  let sourceTop := line.topEnd hsource
  let retainedBottom : ComponentRestrictionEdge source components :=
    ⟨sourceBottom.1.1,
      (source.mem_edgesInMoleculeComponents_iff components
        sourceBottom.1.1).mpr sourceBottom.2⟩
  let retainedTop : ComponentRestrictionEdge source components :=
    ⟨sourceTop.1.1,
      (source.mem_edgesInMoleculeComponents_iff components
        sourceTop.1.1).mpr sourceTop.2⟩
  have hbottom := bottomEndOf_naming hsource components line
  have htop := topEndOf_naming hsource components line
  have hsourcePath := hsource.linePathWellFormed.formsPath line.1
  unfold RawIncidence.FormsOrientedLinePath at hsourcePath ⊢
  rw [hbottom, htop]
  change
    ((targetIncidence hsource components).edgeForm
          (componentRestrictionEdgeNaming source components retainedBottom) =
        .emptyEnd ∧
      (targetIncidence hsource components).edgesOfLine
          (componentRestrictionLineNaming source hsource components line) =
        {componentRestrictionEdgeNaming source components retainedBottom}) ∨
      ((targetIncidence hsource components).edgeForm
          (componentRestrictionEdgeNaming source components retainedBottom) ≠
            .emptyEnd ∧
        (targetIncidence hsource components).edgeForm
          (componentRestrictionEdgeNaming source components retainedTop) ≠
            .emptyEnd ∧
        ∃ (startAtom : (targetIncidence hsource components).Atom)
          (walk : (targetIncidence hsource components).LineTraversal
            (componentRestrictionEdgeNaming source components retainedBottom)
            startAtom
            (componentRestrictionEdgeNaming source components retainedTop)),
          walk.edges.Nodup ∧ walk.atoms.Nodup ∧
            walk.edges.toFinset =
              (targetIncidence hsource components).edgesOfLine
                (componentRestrictionLineNaming source hsource components line))
  rcases hsourcePath with hEmpty | hNonempty
  · left
    refine ⟨?_, ?_⟩
    · exact (ComponentRestrictionConstruction.edgeForm_naming
        hsource components retainedBottom).trans hEmpty.1
    · have howner : source.incidence.lineOfEdge sourceBottom.1.1 = line.1 :=
        hsource.lineEndWellFormed.lineOfEdge_bottomEndOf line.1
      exact edgesOfLine_eq_singleton_naming hsource components line
        sourceBottom.1.1 howner hEmpty.2
  · right
    refine ⟨?_, ?_, ?_⟩
    · intro htargetEmpty
      exact hNonempty.1
        ((ComponentRestrictionConstruction.edgeForm_naming
          hsource components retainedBottom).symm.trans htargetEmpty)
    · intro htargetEmpty
      exact hNonempty.2.1
        ((ComponentRestrictionConstruction.edgeForm_naming
          hsource components retainedTop).symm.trans htargetEmpty)
    · rcases hNonempty.2.2 with
        ⟨startAtom, sourceWalk, hedgeNodup, hatomNodup, hexact⟩
      have hstart : startAtom ∈ source.atomsInMoleculeComponents components :=
        retainedStartAtom_mem components retainedBottom sourceWalk
      let retainedStart : ComponentRestrictionAtom source components :=
        ⟨startAtom, hstart⟩
      let targetWalk := mapTraversal hsource components
        (incoming := retainedBottom) (top := retainedTop)
        (atom := retainedStart) sourceWalk
      refine ⟨componentRestrictionAtomNaming source components retainedStart,
        targetWalk, ?_, ?_, ?_⟩
      · apply List.Nodup.of_map (fun edge =>
          ((componentRestrictionEdgeNaming source components).symm edge).1)
        rw [show targetWalk.edges.map (fun edge =>
            ((componentRestrictionEdgeNaming source components).symm edge).1) =
              sourceWalk.edges by
          exact mapTraversal_edges hsource components
            (incoming := retainedBottom) (top := retainedTop)
            (atom := retainedStart) sourceWalk]
        exact hedgeNodup
      · apply List.Nodup.of_map (fun atom =>
          ((componentRestrictionAtomNaming source components).symm atom).1)
        rw [show targetWalk.atoms.map (fun atom =>
            ((componentRestrictionAtomNaming source components).symm atom).1) =
              sourceWalk.atoms by
          exact mapTraversal_atoms hsource components
            (incoming := retainedBottom) (top := retainedTop)
            (atom := retainedStart) sourceWalk]
        exact hatomNodup
      · exact mapTraversal_toFinset_eq_edgesOfLine hsource components line
          (incoming := retainedBottom) (top := retainedTop)
          (atom := retainedStart) sourceWalk hexact

/-! ## The inherited line-path certificate -/

/-- The canonical restriction to arbitrary complete molecule components
inherits the full exact particle-line path certificate. -/
theorem linePathWellFormed :
    (componentRestrictionIncidence source hsource components)
      |>.LinePathWellFormed where
  bondOrientation := bondOrientation hsource components
  nonemptyEndArity := nonemptyEndArity hsource components
  emptyEndArity := emptyEndArity hsource components
  lineEnds := lineEndWellFormed hsource components
  formsPath targetLine := by
    let line := (componentRestrictionLineNaming source hsource components).symm
      targetLine
    have hname : componentRestrictionLineNaming source hsource components line =
        targetLine :=
      (componentRestrictionLineNaming source hsource components)
        |>.apply_symm_apply _
    exact hname ▸ formsPath_named hsource components line

end ComponentRestrictionLinePathConstruction

end

end Boltzmann.Molecule
