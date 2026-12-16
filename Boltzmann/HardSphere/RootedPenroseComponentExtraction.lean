module

public import Boltzmann.HardSphere.RootedPenroseRetainedCarrier
public import Boltzmann.Molecule.ComponentRestriction

/-!
# Exact retained and discarded molecule extraction boundary

This file formalizes the incidence-level boundary required when Proposition
5.10 passes from the molecule produced by all selected O-creations to its
retained and discarded complete-component restrictions.

The construction is deliberately conservative.  A realization packages two
already supplied labeled molecules together with exact component-restriction
realizations and exact label transport.  It also records, rather than assumes,
that every initial link of the creation target lies wholly in one side of the
component partition.  No unconditional existence theorem is asserted.

The consequences proved below preserve atom-free particle lines, distinguish
the externally selected roots from intrinsic root lines, and use the exact
O-atom equivalence carried by the creation trace.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-- Exact incidence-level evidence for the retained/discarded split in the
proof of Proposition 5.10.

The `initialLinkPartition` field is the explicit no-cross-initial-link
condition needed to reconstruct the target from the two standalone pieces.
A link crossing the component partition would belong to neither internal-link
restriction and would make this equality false. -/
structure Definition510RetainedDiscardedRestrictionRealization
    {N ell s Lambda : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell}
    {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target) where
  retained : LabeledMolecule
  discarded : LabeledMolecule
  retainedRestriction :
    ComponentRestrictionRealization target.data retained.data
      (trace.targetRetainedComponents s_le_N)
  discardedRestriction :
    ComponentRestrictionRealization target.data discarded.data
      (trace.targetDiscardedComponents s_le_N)
  retainedLabel_map : ∀ line,
    retained.labels (retainedRestriction.lineEquiv line) =
      target.labels line.1
  discardedLabel_map : ∀ line,
    discarded.labels (discardedRestriction.lineEquiv line) =
      target.labels line.1
  initialLinkPartition :
    target.data.initialLinksInternalToMoleculeComponents
          (trace.targetRetainedComponents s_le_N) ∪
        target.data.initialLinksInternalToMoleculeComponents
          (trace.targetDiscardedComponents s_le_N) =
      target.data.incidence.linkFinset

/-- Proposition-valued existence boundary for the exact retained/discarded
restriction.  This definition supplies no witness and makes no unconditional
construction claim. -/
def Definition510HasRetainedDiscardedRestrictionRealization
    {N ell s Lambda : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell}
    {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target) : Prop :=
  Nonempty (Definition510RetainedDiscardedRestrictionRealization F trace)

namespace Definition510RetainedDiscardedRestrictionRealization

variable {N ell s Lambda : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base F.1 schedule target}

/-- Every target O-atom belongs to the exact retained source atom carrier. -/
theorem targetOAtom_mem_retainedAtomCarrier
    (atom : target.data.incidence.OAtom) :
    atom.1 ∈ target.data.atomsInMoleculeComponents
      (trace.targetRetainedComponents s_le_N) := by
  let pair := target.data.incidence.bottomPortPair
    target.wellFormed.atomsHaveTwoBottomPorts atom.1
  let edge := target.data.incidence.portEdge pair.first
  have hincidence : target.data.incidence.EdgeAtAtomOnSide atom.1 .bottom edge :=
    target.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem
  have hclusterEndpoint :
      target.data.incidence.deletedClusterOfEdge edge ∈
        target.data.incidence.deletedClusterEndpoints
          target.wellFormed.atomsHaveTwoBottomPorts atom :=
    target.data.incidence
      |>.deletedClusterOfEdge_mem_deletedClusterEndpoints_of_incidence
        target.wellFormed.linePathWellFormed
        target.wellFormed.atomsHaveTwoBottomPorts atom hincidence
  have hclusterRetained :
      target.data.incidence.deletedClusterOfEdge edge ∈
        trace.targetRetainedDeletedClusters s_le_N :=
    trace.targetOAtom_endpoint_mem_targetRetainedDeletedClusters
      F atom (target.data.incidence.deletedClusterOfEdge edge)
        hclusterEndpoint
  have hedgeRetained : target.data.EdgeInMoleculeComponents
      (trace.targetRetainedComponents s_le_N) edge := by
    unfold MoleculeData.EdgeInMoleculeComponents
    have hcomponent :=
      (trace.mem_targetRetainedDeletedClusters_iff s_le_N
        (target.data.incidence.deletedClusterOfEdge edge)).mp hclusterRetained
    exact hcomponent
  rw [target.data.mem_atomsInMoleculeComponents_iff]
  exact ⟨edge, .bottom, hedgeRetained, hincidence⟩

/-- A target O-atom packaged as an element of the retained source atom
carrier. -/
def targetOAtomToRetainedAtomCarrier
    (atom : target.data.incidence.OAtom) :
    ComponentRestrictionAtom target.data
      (trace.targetRetainedComponents s_le_N) :=
  ⟨atom.1, targetOAtom_mem_retainedAtomCarrier atom⟩

@[simp]
theorem targetOAtomToRetainedAtomCarrier_val
    (atom : target.data.incidence.OAtom) :
    (targetOAtomToRetainedAtomCarrier (trace := trace) atom).1 = atom.1 :=
  rfl

/-- No target O-atom belongs to the exact discarded source atom carrier. -/
theorem targetOAtom_not_mem_discardedAtomCarrier
    (atom : target.data.incidence.OAtom) :
    atom.1 ∉ target.data.atomsInMoleculeComponents
      (trace.targetDiscardedComponents s_le_N) := by
  intro hatom
  rw [target.data.mem_atomsInMoleculeComponents_iff] at hatom
  rcases hatom with ⟨edge, side, hedgeDiscarded, hincidence⟩
  have hclusterEndpoint :
      target.data.incidence.deletedClusterOfEdge edge ∈
        target.data.incidence.deletedClusterEndpoints
          target.wellFormed.atomsHaveTwoBottomPorts atom :=
    target.data.incidence
      |>.deletedClusterOfEdge_mem_deletedClusterEndpoints_of_incidence
        target.wellFormed.linePathWellFormed
        target.wellFormed.atomsHaveTwoBottomPorts atom hincidence
  have hclusterRetained :
      target.data.incidence.deletedClusterOfEdge edge ∈
        trace.targetRetainedDeletedClusters s_le_N :=
    trace.targetOAtom_endpoint_mem_targetRetainedDeletedClusters
      F atom (target.data.incidence.deletedClusterOfEdge edge)
        hclusterEndpoint
  have hcomponentRetained :
      target.data.incidence.moleculeComponentOfEdge edge ∈
        trace.targetRetainedComponents s_le_N :=
    (trace.mem_targetRetainedDeletedClusters_iff s_le_N
      (target.data.incidence.deletedClusterOfEdge edge)).mp hclusterRetained
  have hcomponentDiscarded :
      target.data.incidence.moleculeComponentOfEdge edge ∈
        trace.targetDiscardedComponents s_le_N := by
    exact hedgeDiscarded
  exact ((trace.mem_targetDiscardedComponents_iff s_le_N
    (target.data.incidence.moleculeComponentOfEdge edge)).mp
      hcomponentDiscarded) hcomponentRetained

/-- Exact equivalence between the O-atoms of the standalone retained
molecule and all O-atoms of the creation target. -/
def retainedOAtomEquivTargetOAtom
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.retained.data.incidence.OAtom ≃
      target.data.incidence.OAtom where
  toFun atom := by
    let sourceAtom := realization.retainedRestriction.atomEquiv.symm atom.1
    refine ⟨sourceAtom.1, ?_⟩
    have hmap := realization.retainedRestriction.atomKind_map sourceAtom
    have htargetKind : realization.retained.data.incidence.atomKind
        (realization.retainedRestriction.atomEquiv sourceAtom) = .O := by
      simpa [sourceAtom] using atom.2
    exact hmap.symm.trans htargetKind
  invFun atom := by
    let sourceAtom := targetOAtomToRetainedAtomCarrier
      (trace := trace) atom
    refine ⟨realization.retainedRestriction.atomEquiv sourceAtom, ?_⟩
    exact (realization.retainedRestriction.atomKind_map sourceAtom).trans atom.2
  left_inv atom := by
    apply Subtype.ext
    let sourceAtom := realization.retainedRestriction.atomEquiv.symm atom.1
    have hsource : targetOAtomToRetainedAtomCarrier (trace := trace)
        ⟨sourceAtom.1, by
          have hmap := realization.retainedRestriction.atomKind_map sourceAtom
          have htargetKind : realization.retained.data.incidence.atomKind
              (realization.retainedRestriction.atomEquiv sourceAtom) = .O := by
            simpa [sourceAtom] using atom.2
          exact hmap.symm.trans htargetKind⟩ = sourceAtom := by
      apply Subtype.ext
      rfl
    change realization.retainedRestriction.atomEquiv
        (targetOAtomToRetainedAtomCarrier (trace := trace) ⟨sourceAtom.1, _⟩) =
      atom.1
    rw [hsource]
    exact realization.retainedRestriction.atomEquiv.apply_symm_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    simp [targetOAtomToRetainedAtomCarrier]

/-- The retained O-atoms correspond exactly to the selected forest edges. -/
def retainedOAtomEquivSelectionForestEdge
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.retained.data.incidence.OAtom ≃
      {overlap : Definition510PossibleOverlap base // overlap ∈ F.1} :=
  realization.retainedOAtomEquivTargetOAtom.trans
    trace.canonicalTargetOAtomEquivSet

/-- The standalone discarded restriction is exactly a C-molecule: it has no
O-atoms. -/
theorem discarded_isCMolecule
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.discarded.data.IsCMolecule := by
  intro atom
  let sourceAtom := realization.discardedRestriction.atomEquiv.symm atom
  have hmap := realization.discardedRestriction.atomKind_map sourceAtom
  have hatom : realization.discardedRestriction.atomEquiv sourceAtom = atom :=
    realization.discardedRestriction.atomEquiv.apply_symm_apply atom
  cases hkind : target.data.incidence.atomKind sourceAtom.1 with
  | C => simpa [hatom, hkind] using hmap
  | O =>
      let hoverlap : target.data.incidence.OAtom := ⟨sourceAtom.1, hkind⟩
      have hnot := targetOAtom_not_mem_discardedAtomCarrier
        (trace := trace) hoverlap
      change sourceAtom.1 ∉ target.data.atomsInMoleculeComponents
        (trace.targetDiscardedComponents s_le_N) at hnot
      exact False.elim (hnot sourceAtom.2)

/-- The retained O-atom carrier has the exact selected-forest cardinality. -/
theorem card_retainedOAtom_eq_selectionForest_card
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Fintype.card realization.retained.data.incidence.OAtom = F.1.card := by
  calc
    Fintype.card realization.retained.data.incidence.OAtom =
        Fintype.card
          {overlap : Definition510PossibleOverlap base // overlap ∈ F.1} :=
      Fintype.card_congr realization.retainedOAtomEquivSelectionForestEdge
    _ = F.1.card := Fintype.card_coe _

/-- The retained overlap-atom number is the exact selected-forest
cardinality. -/
theorem retained_overlapAtomNumber_eq_selectionForest_card
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.retained.data.incidence.overlapAtomNumber = F.1.card := by
  rw [RawIncidence.overlapAtomNumber,
    ← realization.retained.data.incidence
      |>.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
  exact realization.card_retainedOAtom_eq_selectionForest_card

/-- Restriction removes no O-atom: the retained molecule and the creation
target have the same overlap-atom number. -/
theorem retained_overlapAtomNumber_eq_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.retained.data.incidence.overlapAtomNumber =
      target.data.incidence.overlapAtomNumber :=
  realization.retained_overlapAtomNumber_eq_selectionForest_card.trans
    trace.target_overlapAtomNumber_eq_card.symm

/-- The retained O-atom sign is the literal selected-forest sign. -/
theorem retained_overlapAtomSign_eq_selectionForest_sign
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    overlapAtomSign realization.retained.data = (-1 : ℝ) ^ F.1.card := by
  rw [overlapAtomSign,
    realization.retained_overlapAtomNumber_eq_selectionForest_card]

/-- Restriction removes no O-atom sign: the retained and creation-target
signs agree exactly. -/
theorem retained_overlapAtomSign_eq_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    overlapAtomSign realization.retained.data =
      overlapAtomSign target.data := by
  unfold overlapAtomSign
  rw [realization.retained_overlapAtomNumber_eq_target]

/-- The discarded C-molecule has zero overlap-atom number. -/
theorem discarded_overlapAtomNumber_eq_zero
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.discarded.data.incidence.overlapAtomNumber = 0 :=
  realization.discarded_isCMolecule.overlapAtomNumber_eq_zero

/-- The discarded C-molecule has positive unit O-atom sign. -/
theorem discarded_overlapAtomSign_eq_one
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    overlapAtomSign realization.discarded.data = 1 := by
  rw [overlapAtomSign, realization.discarded_overlapAtomNumber_eq_zero]
  norm_num

/-! ## Complete-component equivalence induced by a restriction -/

/-- Local complete-edge adjacency is preserved and reflected by an exact
component restriction. -/
private theorem restrictionMoleculeEdgeAdjacent_iff
    {source standalone : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction :
      ComponentRestrictionRealization source standalone components)
    (first second : ComponentRestrictionEdge source components) :
    standalone.incidence.MoleculeEdgeAdjacent
        (restriction.edgeEquiv first) (restriction.edgeEquiv second) ↔
      source.incidence.MoleculeEdgeAdjacent first.1 second.1 := by
  constructor
  · rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
    let sourceAtom := restriction.atomEquiv.symm atom
    have hfirstMap : standalone.incidence.EdgeAtAtomOnSide
        (restriction.atomEquiv sourceAtom) firstSide
        (restriction.edgeEquiv first) := by
      simpa [sourceAtom] using hfirst
    have hsecondMap : standalone.incidence.EdgeAtAtomOnSide
        (restriction.atomEquiv sourceAtom) secondSide
        (restriction.edgeEquiv second) := by
      simpa [sourceAtom] using hsecond
    exact ⟨sourceAtom.1, firstSide, secondSide,
      (restriction.edgeAtAtomOnSide_iff sourceAtom firstSide first).mp
        hfirstMap,
      (restriction.edgeAtAtomOnSide_iff sourceAtom secondSide second).mp
        hsecondMap⟩
  · rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
    let sourceAtom : ComponentRestrictionAtom source components :=
      ComponentRestrictionAtom.ofEdgeAt first atom firstSide hfirst
    refine ⟨restriction.atomEquiv sourceAtom, firstSide, secondSide,
      (restriction.edgeAtAtomOnSide_iff sourceAtom firstSide first).mpr
        hfirst, ?_⟩
    exact (restriction.edgeAtAtomOnSide_iff sourceAtom secondSide second).mpr
      hsecond

/-- Complete-component connectivity in the standalone restriction reflects
to connectivity of the unique source edge preimages. -/
private theorem restrictionSameMoleculeComponent_reflect
    {source standalone : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction :
      ComponentRestrictionRealization source standalone components)
    {first second : standalone.incidence.Edge}
    (hsame : standalone.incidence.SameMoleculeComponent first second) :
    source.incidence.SameMoleculeComponent
      (restriction.edgeEquiv.symm first).1
      (restriction.edgeEquiv.symm second).1 := by
  induction hsame with
  | rel first second hadjacent =>
      apply Relation.EqvGen.rel _ _
      apply (restrictionMoleculeEdgeAdjacent_iff restriction
        (restriction.edgeEquiv.symm first)
        (restriction.edgeEquiv.symm second)).mp
      simpa using hadjacent
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Complete-component connectivity between selected source edges maps into
the standalone restriction. -/
private theorem restrictionSameMoleculeComponent_map
    {source standalone : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction :
      ComponentRestrictionRealization source standalone components)
    {first second : source.incidence.Edge}
    (hfirst : first ∈ source.edgesInMoleculeComponents components)
    (hsecond : second ∈ source.edgesInMoleculeComponents components)
    (hsame : source.incidence.SameMoleculeComponent first second) :
    standalone.incidence.SameMoleculeComponent
      (restriction.edgeEquiv ⟨first, hfirst⟩)
      (restriction.edgeEquiv ⟨second, hsecond⟩) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        ((restrictionMoleculeEdgeAdjacent_iff restriction
          ⟨first, hfirst⟩ ⟨second, hsecond⟩).mpr hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second hsame ih =>
      exact Relation.EqvGen.symm _ _ (ih hsecond hfirst)
  | trans first middle last hfirstMiddle hmiddleLast ihFirst ihSecond =>
      let retainedFirst : ComponentRestrictionEdge source components :=
        ⟨first, hfirst⟩
      let retainedMiddle := retainedFirst.ofSameMoleculeComponent middle
        hfirstMiddle
      exact Relation.EqvGen.trans _ _ _
        (ihFirst hfirst retainedMiddle.2)
        (ihSecond retainedMiddle.2 hsecond)

/-- Any exact component-restriction realization induces an equivalence from
the complete components of its standalone molecule to exactly the selected
complete source components. -/
def componentEquivSelectedSource
    {source standalone : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction :
      ComponentRestrictionRealization source standalone components) :
    standalone.incidence.MoleculeComponent ≃
      {component : source.incidence.MoleculeComponent //
        component ∈ components} where
  toFun component := Quotient.lift
    (fun edge : standalone.incidence.Edge =>
      ⟨source.incidence.moleculeComponentOfEdge
          (restriction.edgeEquiv.symm edge).1,
        restriction.sourceComponentOf_targetEdge_mem edge⟩)
    (by
      intro first second hsame
      apply Subtype.ext
      apply (source.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr
      exact restrictionSameMoleculeComponent_reflect restriction hsame)
    component
  invFun component := by
    let sourceEdge := Quotient.out component.1
    have hsourceEdge : sourceEdge ∈
        source.edgesInMoleculeComponents components := by
      rw [source.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      have hout : source.incidence.moleculeComponentOfEdge sourceEdge =
          component.1 := by
        change Quotient.mk _ sourceEdge = component.1
        dsimp [sourceEdge]
        exact Quotient.out_eq component.1
      rw [hout]
      exact component.2
    exact standalone.incidence.moleculeComponentOfEdge
      (restriction.edgeEquiv ⟨sourceEdge, hsourceEdge⟩)
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro edge
    apply (standalone.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr
    let sourcePreimage := restriction.edgeEquiv.symm edge
    let sourceComponent :=
      source.incidence.moleculeComponentOfEdge sourcePreimage.1
    let chosenSourceEdge := Quotient.out sourceComponent
    have hchosenComponent :
        source.incidence.moleculeComponentOfEdge chosenSourceEdge =
          sourceComponent :=
      Quotient.out_eq sourceComponent
    have hchosenSelected : chosenSourceEdge ∈
        source.edgesInMoleculeComponents components := by
      rw [source.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      rw [hchosenComponent]
      exact restriction.sourceComponentOf_targetEdge_mem edge
    have hsourceSame : source.incidence.SameMoleculeComponent
        chosenSourceEdge sourcePreimage.1 :=
      (source.incidence.moleculeComponentOfEdge_eq_iff _ _).mp
        hchosenComponent
    have hmapped := restrictionSameMoleculeComponent_map restriction
      hchosenSelected sourcePreimage.2 hsourceSame
    simpa [sourcePreimage, sourceComponent, chosenSourceEdge] using hmapped
  right_inv component := by
    apply Subtype.ext
    let sourceEdge := Quotient.out component.1
    have hsourceEdge : sourceEdge ∈
        source.edgesInMoleculeComponents components := by
      rw [source.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      have hout : source.incidence.moleculeComponentOfEdge sourceEdge =
          component.1 := by
        change Quotient.mk _ sourceEdge = component.1
        dsimp [sourceEdge]
        exact Quotient.out_eq component.1
      rw [hout]
      exact component.2
    change source.incidence.moleculeComponentOfEdge
        (restriction.edgeEquiv.symm
          (restriction.edgeEquiv ⟨sourceEdge, hsourceEdge⟩)).1 = component.1
    rw [restriction.edgeEquiv.symm_apply_apply]
    exact Quotient.out_eq component.1

/-- The component equivalence sends the component of a standalone edge to
the selected source component of its unique source preimage. -/
@[simp]
theorem componentEquivSelectedSource_moleculeComponentOfEdge
    {source standalone : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction :
      ComponentRestrictionRealization source standalone components)
    (edge : standalone.incidence.Edge) :
    (componentEquivSelectedSource restriction
      (standalone.incidence.moleculeComponentOfEdge edge)).1 =
        source.incidence.moleculeComponentOfEdge
          (restriction.edgeEquiv.symm edge).1 :=
  rfl

/-- Exact complete-component equivalence for the retained standalone
molecule. -/
def retainedComponentEquivTargetRetainedComponent
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.retained.data.incidence.MoleculeComponent ≃
      {component : Definition57ExactComponent target //
        component ∈ trace.targetRetainedComponents s_le_N} :=
  componentEquivSelectedSource realization.retainedRestriction

/-- Exact complete-component equivalence for the discarded standalone
molecule. -/
def discardedComponentEquivTargetDiscardedComponent
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.discarded.data.incidence.MoleculeComponent ≃
      {component : Definition57ExactComponent target //
        component ∈ trace.targetDiscardedComponents s_le_N} :=
  componentEquivSelectedSource realization.discardedRestriction

/-! ## Explicit initial-link no-cross consequence -/

/-- Every target initial link is internal to the retained restriction or to
the discarded restriction.  This is a consequence of the explicit
`initialLinkPartition` field, not of the component partition alone. -/
theorem targetInitialLink_internal_retained_or_discarded
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (link : target.data.incidence.Link) :
    target.data.InitialLinkInternalToMoleculeComponents
        (trace.targetRetainedComponents s_le_N) link ∨
      target.data.InitialLinkInternalToMoleculeComponents
        (trace.targetDiscardedComponents s_le_N) link := by
  have hlink : link ∈
      target.data.initialLinksInternalToMoleculeComponents
            (trace.targetRetainedComponents s_le_N) ∪
          target.data.initialLinksInternalToMoleculeComponents
            (trace.targetDiscardedComponents s_le_N) := by
    rw [realization.initialLinkPartition]
    simp
  rcases Finset.mem_union.mp hlink with hretained | hdiscarded
  · exact Or.inl
      ((target.data.mem_initialLinksInternalToMoleculeComponents_iff
        (trace.targetRetainedComponents s_le_N) link).mp hretained)
  · exact Or.inr
      ((target.data.mem_initialLinksInternalToMoleculeComponents_iff
        (trace.targetDiscardedComponents s_le_N) link).mp hdiscarded)

/-! ## Exact particle-line and physical-label partition -/

/-- Membership in the retained restriction line carrier is exactly
membership in the trace's retained line carrier.  This includes atom-free
lines because both sides are defined by complete-component ownership. -/
theorem mem_retainedRestrictionLineCarrier_iff
    (line : target.data.incidence.Line) :
    line ∈ target.data.linesInMoleculeComponents
        target.wellFormed.lineEndWellFormed
        (trace.targetRetainedComponents s_le_N) ↔
      line ∈ trace.targetRetainedLines s_le_N := by
  rw [target.data.mem_linesInMoleculeComponents_iff,
    trace.mem_targetRetainedLines_iff]
  rfl

/-- Membership in the discarded restriction line carrier is exactly
membership in the trace's discarded line carrier, including atom-free
lines. -/
theorem mem_discardedRestrictionLineCarrier_iff
    (line : target.data.incidence.Line) :
    line ∈ target.data.linesInMoleculeComponents
        target.wellFormed.lineEndWellFormed
        (trace.targetDiscardedComponents s_le_N) ↔
      line ∈ trace.targetDiscardedLines s_le_N := by
  rw [target.data.mem_linesInMoleculeComponents_iff,
    trace.mem_targetDiscardedLines_iff,
    trace.mem_targetRetainedLines_iff]
  unfold MoleculeData.LineInMoleculeComponents
  rw [trace.mem_targetDiscardedComponents_iff]
  rfl

/-- The exact retained restriction line finset equals the trace's retained
line finset. -/
theorem retainedRestrictionLineCarrier_eq_targetRetainedLines :
    target.data.linesInMoleculeComponents
        target.wellFormed.lineEndWellFormed
        (trace.targetRetainedComponents s_le_N) =
      trace.targetRetainedLines s_le_N := by
  ext line
  exact mem_retainedRestrictionLineCarrier_iff (trace := trace) line

/-- The exact discarded restriction line finset equals the trace's
discarded line finset. -/
theorem discardedRestrictionLineCarrier_eq_targetDiscardedLines :
    target.data.linesInMoleculeComponents
        target.wellFormed.lineEndWellFormed
        (trace.targetDiscardedComponents s_le_N) =
      trace.targetDiscardedLines s_le_N := by
  ext line
  exact mem_discardedRestrictionLineCarrier_iff (trace := trace) line

/-- A natural number occurs as a retained physical label exactly when it is
the target label of a retained target line. -/
theorem mem_retainedLabelSet_iff
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (label : ℕ) :
    label ∈ realization.retained.labels.labelSet ↔
      ∃ line : target.data.incidence.Line,
        line ∈ trace.targetRetainedLines s_le_N ∧
          target.labels line = label := by
  constructor
  · intro hlabel
    obtain ⟨retainedLine, hretainedLabel⟩ :=
      (realization.retained.labels.mem_labelSet label).mp hlabel
    let sourceLine :=
      realization.retainedRestriction.lineEquiv.symm retainedLine
    refine ⟨sourceLine.1,
      (mem_retainedRestrictionLineCarrier_iff (trace := trace)
        sourceLine.1).mp sourceLine.2, ?_⟩
    rw [← realization.retainedLabel_map sourceLine]
    simpa [sourceLine] using hretainedLabel
  · rintro ⟨line, hline, hlabel⟩
    let sourceLine : ComponentRestrictionLine target.data
        target.wellFormed.lineEndWellFormed
        (trace.targetRetainedComponents s_le_N) :=
      ⟨line, (mem_retainedRestrictionLineCarrier_iff
        (trace := trace) line).mpr hline⟩
    apply (realization.retained.labels.mem_labelSet label).mpr
    refine ⟨realization.retainedRestriction.lineEquiv sourceLine, ?_⟩
    exact (realization.retainedLabel_map sourceLine).trans hlabel

/-- A natural number occurs as a discarded physical label exactly when it is
the target label of a discarded target line. -/
theorem mem_discardedLabelSet_iff
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (label : ℕ) :
    label ∈ realization.discarded.labels.labelSet ↔
      ∃ line : target.data.incidence.Line,
        line ∈ trace.targetDiscardedLines s_le_N ∧
          target.labels line = label := by
  constructor
  · intro hlabel
    obtain ⟨discardedLine, hdiscardedLabel⟩ :=
      (realization.discarded.labels.mem_labelSet label).mp hlabel
    let sourceLine :=
      realization.discardedRestriction.lineEquiv.symm discardedLine
    refine ⟨sourceLine.1,
      (mem_discardedRestrictionLineCarrier_iff (trace := trace)
        sourceLine.1).mp sourceLine.2, ?_⟩
    rw [← realization.discardedLabel_map sourceLine]
    simpa [sourceLine] using hdiscardedLabel
  · rintro ⟨line, hline, hlabel⟩
    let sourceLine : ComponentRestrictionLine target.data
        target.wellFormed.lineEndWellFormed
        (trace.targetDiscardedComponents s_le_N) :=
      ⟨line, (mem_discardedRestrictionLineCarrier_iff
        (trace := trace) line).mpr hline⟩
    apply (realization.discarded.labels.mem_labelSet label).mpr
    refine ⟨realization.discardedRestriction.lineEquiv sourceLine, ?_⟩
    exact (realization.discardedLabel_map sourceLine).trans hlabel

/-! ## External physical roots versus intrinsic root lines -/

/-- Intrinsic root-line status is transported exactly by the retained
restriction.  This statement concerns the molecule's finish-layer predicate,
not the externally selected physical root interval `[1,s]`. -/
theorem retainedIsRootLine_iff_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (line : ComponentRestrictionLine target.data
      realization.retainedRestriction.sourceWellFormed.lineEndWellFormed
      (trace.targetRetainedComponents s_le_N)) :
    realization.retained.data.layers.IsRootLine
        (realization.retainedRestriction.lineEquiv line) ↔
      target.data.layers.IsRootLine line.1 :=
  realization.retainedRestriction.isRootLine_iff line

/-- Every standalone retained component corresponds to a target component
containing a physical line label in the external root interval `[1,s]`.
The label belongs to the retained standalone label set, but no intrinsic
`IsRootLine` conclusion is drawn from its numerical value. -/
theorem retainedComponent_hasExternalPhysicalRootLabel
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (component :
      realization.retained.data.incidence.MoleculeComponent) :
    ∃ line : target.data.incidence.Line,
      definition57ExactComponentOfLine target line =
          (realization.retainedComponentEquivTargetRetainedComponent
            component).1 ∧
        target.labels line ∈ realization.retained.labels.labelSet ∧
        target.labels line ∈ Finset.Icc 1 s := by
  let sourceComponent :=
    realization.retainedComponentEquivTargetRetainedComponent component
  obtain ⟨line, howner, hexternal⟩ :=
    trace.exists_line_label_mem_Icc_of_mem_targetRetainedComponents
      s_le_N sourceComponent.1 sourceComponent.2
  have hlineRetained : line ∈ trace.targetRetainedLines s_le_N :=
    (trace.mem_targetRetainedLines_iff s_le_N line).mpr (by
      rw [howner]
      exact sourceComponent.2)
  have hlabelRetained : target.labels line ∈
      realization.retained.labels.labelSet :=
    (realization.mem_retainedLabelSet_iff (target.labels line)).mpr
      ⟨line, hlineRetained, rfl⟩
  exact ⟨line, howner, hlabelRetained, hexternal⟩

/-- Retained and discarded standalone molecules have disjoint physical label
sets. -/
theorem retainedLabelSet_disjoint_discardedLabelSet
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Disjoint realization.retained.labels.labelSet
      realization.discarded.labels.labelSet := by
  rw [Finset.disjoint_left]
  intro label hretained hdiscarded
  obtain ⟨retainedLine, hretainedLine, hretainedLabel⟩ :=
    (realization.mem_retainedLabelSet_iff label).mp hretained
  obtain ⟨discardedLine, hdiscardedLine, hdiscardedLabel⟩ :=
    (realization.mem_discardedLabelSet_iff label).mp hdiscarded
  have hline : retainedLine = discardedLine :=
    target.labels.injective (hretainedLabel.trans hdiscardedLabel.symm)
  subst discardedLine
  exact ((trace.mem_targetDiscardedLines_iff s_le_N retainedLine).mp
    hdiscardedLine) hretainedLine

/-- The retained and discarded physical label sets reconstruct the full
physical label set of the creation target. -/
theorem retainedLabelSet_union_discardedLabelSet_eq_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.retained.labels.labelSet ∪
        realization.discarded.labels.labelSet =
      target.labels.labelSet := by
  ext label
  constructor
  · intro hlabel
    rcases Finset.mem_union.mp hlabel with hretained | hdiscarded
    · obtain ⟨line, _, hlineLabel⟩ :=
        (realization.mem_retainedLabelSet_iff label).mp hretained
      exact (target.labels.mem_labelSet label).mpr ⟨line, hlineLabel⟩
    · obtain ⟨line, _, hlineLabel⟩ :=
        (realization.mem_discardedLabelSet_iff label).mp hdiscarded
      exact (target.labels.mem_labelSet label).mpr ⟨line, hlineLabel⟩
  · intro hlabel
    obtain ⟨line, hlineLabel⟩ :=
      (target.labels.mem_labelSet label).mp hlabel
    by_cases hretained : line ∈ trace.targetRetainedLines s_le_N
    · exact Finset.mem_union_left _
        ((realization.mem_retainedLabelSet_iff label).mpr
          ⟨line, hretained, hlineLabel⟩)
    · exact Finset.mem_union_right _
        ((realization.mem_discardedLabelSet_iff label).mpr
          ⟨line,
            (trace.mem_targetDiscardedLines_iff s_le_N line).mpr hretained,
            hlineLabel⟩)

/-- The retained and discarded label sets partition the literal ambient
label interval `[1,N]` inherited from the creation target.  The external
root interval `[1,s]` remains a distinct source-facing selection. -/
theorem retainedLabelSet_union_discardedLabelSet_eq_full
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.retained.labels.labelSet ∪
        realization.discarded.labels.labelSet =
      Finset.Icc 1 N := by
  rw [realization.retainedLabelSet_union_discardedLabelSet_eq_target,
    trace.target_labelSet_eq_full]

/-- The discarded physical labels are exactly the complement of the retained
labels inside the target label set. -/
theorem discardedLabelSet_eq_targetLabelSet_sdiff_retainedLabelSet
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.discarded.labels.labelSet =
      target.labels.labelSet \ realization.retained.labels.labelSet := by
  have hdisjoint := realization.retainedLabelSet_disjoint_discardedLabelSet
  have hunion :=
    realization.retainedLabelSet_union_discardedLabelSet_eq_target
  ext label
  constructor
  · intro hdiscarded
    rw [Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rw [← hunion]
      exact Finset.mem_union_right _ hdiscarded
    · exact fun hretained =>
        (Finset.disjoint_left.mp hdisjoint) hretained hdiscarded
  · intro hcomplement
    rw [Finset.mem_sdiff] at hcomplement
    have hpartition : label ∈
        realization.retained.labels.labelSet ∪
          realization.discarded.labels.labelSet := by
      rw [hunion]
      exact hcomplement.1
    rcases Finset.mem_union.mp hpartition with hretained | hdiscarded
    · exact False.elim (hcomplement.2 hretained)
    · exact hdiscarded

/-- Equivalent full-interval complement form of the discarded label set. -/
theorem discardedLabelSet_eq_full_sdiff_retainedLabelSet
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.discarded.labels.labelSet =
      Finset.Icc 1 N \ realization.retained.labels.labelSet := by
  rw [realization.discardedLabelSet_eq_targetLabelSet_sdiff_retainedLabelSet,
    trace.target_labelSet_eq_full]

end Definition510RetainedDiscardedRestrictionRealization

end

end Boltzmann.HardSphere
