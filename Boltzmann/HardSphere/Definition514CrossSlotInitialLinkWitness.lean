module

public import Boltzmann.HardSphere.Equation588Definition57RootEmptyNonimplication
public import Boltzmann.HardSphere.Definition514MarkedClassComponentRepresentation
public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport

/-!
# A current-model initial link outside every canonical component slot

Definition 3.1(3), printed p. 26, permits initial links at lowest layer one.
The current `MoleculeComponent` carrier is generated only by incidence at
atoms. This file constructs two actual empty root lines at layer one, joined
by one original initial link, with empty previous marking. Every field of
the molecule and the current exact Definition-5.7 predicate is proved.

Both lines are singleton components in this current carrier. Consequently
the canonical residual is empty and no single-root slot contains both ends
of the link. This is a concrete nonimplication for the current model's
canonical-slot coverage, not a counterexample to the paper. The prose
component convention in Definition 3.11, the separate physical zero-link
carrier, and the requirement that physical `H_0` include initial-link lines
are not identified with this unrestricted marked representative.

No forward-choice equality, global decoder noninjectivity, or operator
identity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Combinatorics
open Classical

noncomputable section

private def crossSlotOwner : EdgeId 2 ≃ LineId 2 :=
  Identity.equivFin.trans Identity.equivFin.symm

private def crossSlotRaw : RawIncidence where
  atomCount := 0
  edgeCount := 2
  portCount := 0
  lineCount := 2
  linkCount := 1
  atomKind atom := (Identity.equivFin atom).elim0
  edgeForm _ := .emptyEnd
  portEdge port := (Identity.equivFin port).elim0
  portAtom port := (Identity.equivFin port).elim0
  portSide port := (Identity.equivFin port).elim0
  lineOfEdge := crossSlotOwner

private theorem crossSlot_edgesOfLine (line : crossSlotRaw.Line) :
    crossSlotRaw.edgesOfLine line = {crossSlotOwner.symm line} := by
  ext edge
  exact (RawIncidence.mem_edgesOfLine crossSlotRaw line edge).trans
    (crossSlotOwner.apply_eq_iff_eq_symm_apply.trans Finset.mem_singleton.symm)

private theorem crossSlot_lineEnds : crossSlotRaw.LineEndWellFormed where
  bottomEnd_card line := by
    have fiber : crossSlotRaw.bottomEndsOfLine line = {crossSlotOwner.symm line} := by
      ext edge
      exact (RawIncidence.mem_bottomEndsOfLine crossSlotRaw line edge).trans
        ((and_iff_right (crossSlotRaw.isBottomEnd_of_emptyEnd rfl)).trans
          (crossSlotOwner.apply_eq_iff_eq_symm_apply.trans Finset.mem_singleton.symm))
    rw [fiber]
    exact Finset.card_singleton _
  topEnd_card line := by
    have fiber : crossSlotRaw.topEndsOfLine line = {crossSlotOwner.symm line} := by
      ext edge
      exact (RawIncidence.mem_topEndsOfLine crossSlotRaw line edge).trans
        ((and_iff_right (crossSlotRaw.isTopEnd_of_emptyEnd rfl)).trans
          (crossSlotOwner.apply_eq_iff_eq_symm_apply.trans Finset.mem_singleton.symm))
    rw [fiber]
    exact Finset.card_singleton _

private theorem crossSlot_linePath : crossSlotRaw.LinePathWellFormed where
  bondOrientation := {
    bottomPort_card := by
      intro edge bond
      change EdgeForm.emptyEnd = .bond at bond
      cases bond
    topPort_card := by
      intro edge bond
      change EdgeForm.emptyEnd = .bond at bond
      cases bond }
  nonemptyEndArity := by
    intro edge status form
    change EdgeForm.emptyEnd = .nonemptyEnd status at form
    cases form
  emptyEndArity := by
    intro edge _
    have empty : crossSlotRaw.portsOfEdge edge = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro port _
      exact (Identity.equivFin port).elim0
    rw [empty]
    rfl
  lineEnds := crossSlot_lineEnds
  formsPath line := by
    refine Or.inl ⟨rfl, ?_⟩
    rw [crossSlot_edgesOfLine]
    have edgeEqual : crossSlotOwner.symm line =
        (crossSlot_lineEnds.bottomEndOf line).1 := by
      apply crossSlotOwner.injective
      exact (crossSlotOwner.apply_symm_apply line).trans
        (crossSlot_lineEnds.lineOfEdge_bottomEndOf line).symm
    rw [edgeEqual]
    rfl

private def crossSlotLayers : LayerData crossSlotRaw where
  bounds := equation588RootedEmptyLineBounds 1
  atomLayer atom := (Identity.equivFin atom).elim0
  startLayer _ := (equation588RootedEmptyLineBounds 1).bottom
  finishLayer _ := .rootSentinel

private def crossSlotFirstEnd : crossSlotRaw.BottomEnd :=
  ⟨Identity.equivFin.symm (0 : Fin 2), crossSlotRaw.isBottomEnd_of_emptyEnd rfl⟩

private def crossSlotSecondEnd : crossSlotRaw.BottomEnd :=
  ⟨Identity.equivFin.symm (1 : Fin 2), crossSlotRaw.isBottomEnd_of_emptyEnd rfl⟩

private def crossSlotData : MoleculeData where
  incidence := crossSlotRaw
  layers := crossSlotLayers
  links := ⟨fun _ => Sym2.mk crossSlotFirstEnd crossSlotSecondEnd⟩

private theorem crossSlot_wellFormed : crossSlotData.WellFormed where
  linePathWellFormed := crossSlot_linePath
  atomsHaveTwoTopPorts := by
    intro atom
    exact (Identity.equivFin atom).elim0
  atomsHaveTwoBottomPorts := by
    intro atom
    exact (Identity.equivFin atom).elim0
  parentAcyclic := by
    intro atom _
    exact (Identity.equivFin atom).elim0
  layerWellFormed := {
    parentLayersMonotone := by
      intro atom _ _
      exact (Identity.equivFin atom).elim0
    atomsWithinLifespans := by
      intro atom _ _
      exact (Identity.equivFin atom).elim0 }
  initialLinkWellFormed := {
    linkEnds_injective := by
      intro first second _
      exact Identity.equivFin.injective
        (show (Identity.equivFin first : Fin 1) = Identity.equivFin second from
          Subsingleton.elim _ _)
    ellLo_eq_one := fun _ => rfl
    endpoints_start_at_one := by
      intro link endEdge _
      rfl }

private def crossSlotMolecule : LabeledMolecule where
  data := crossSlotData
  wellFormed := crossSlot_wellFormed
  labels := ⟨⟨fun line => (Identity.equivFin line).1 + 1, by
    intro first second equal
    apply Identity.equivFin.injective
    apply Fin.ext
    exact Nat.add_right_cancel equal⟩⟩

private theorem crossSlot_componentEdge_injective :
    Function.Injective crossSlotRaw.moleculeComponentOfEdge := by
  intro first second equal
  have related := (crossSlotRaw.moleculeComponentOfEdge_eq_iff first second).mp equal
  clear equal
  induction related with
  | rel first second adjacent =>
      obtain ⟨atom, _⟩ := adjacent
      exact (Identity.equivFin atom).elim0
  | refl edge => rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

private theorem crossSlot_componentLine_injective :
    Function.Injective (definition57ExactComponentOfLine crossSlotMolecule) := by
  intro first second equal
  have endsEqual := crossSlot_componentEdge_injective equal
  exact (crossSlotMolecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf first).symm.trans
    ((congrArg crossSlotRaw.lineOfEdge endsEqual).trans
      (crossSlotMolecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf second))

private theorem crossSlot_componentRoot
    (component : Definition57ExactComponent crossSlotMolecule) :
    Definition57ExactComponentContainsRoot crossSlotMolecule component := by
  refine Quotient.inductionOn component ?_
  intro edge
  refine ⟨crossSlotOwner edge, rfl, ?_⟩
  apply congrArg crossSlotRaw.moleculeComponentOfEdge
  apply crossSlotOwner.injective
  exact crossSlotMolecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf
    (crossSlotOwner edge)

private theorem crossSlot_rootLabels :
    crossSlotMolecule.labels.rootLabelSet crossSlotMolecule.data.layers = {1, 2} := by
  ext label
  rw [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, _, equal⟩
    have bound := (Identity.equivFin line).isLt
    change (Identity.equivFin line).1 + 1 = label at equal
    change (Identity.equivFin line).1 < 2 at bound
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro member
    rcases Finset.mem_insert.mp member with equal | member
    · subst label
      exact ⟨Identity.equivFin.symm (0 : Fin 2), rfl, rfl⟩
    · have equal := Finset.mem_singleton.mp member
      subst label
      exact ⟨Identity.equivFin.symm (1 : Fin 2), rfl, rfl⟩

private theorem crossSlot_isC : crossSlotData.IsCMolecule := by
  intro atom
  exact (Identity.equivFin atom).elim0

private theorem crossSlot_clusterBounds :
    Definition57ExactEveryClusterWithinBounds { Lambda := 2, Gamma := 1 }
      crossSlotMolecule := by
  intro cluster
  refine ⟨definition57ExactClusterParticleNumber_le_lineCount crossSlotMolecule cluster, ?_⟩
  have empty : definition57ExactClusterCAtoms crossSlotMolecule cluster = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro atom _
    exact (Identity.equivFin atom.1).elim0
  rw [definition57ExactClusterRecollisionNumber_eq_zero_of_cAtoms_eq_empty
    crossSlotMolecule cluster empty]
  norm_num

private theorem crossSlot_forest : Definition57ExactClusterGraphIsForest crossSlotMolecule := by
  let graph := crossSlotRaw.deletedClusterGraph crossSlot_wellFormed.atomsHaveTwoBottomPorts
  apply graph.isForest_of_accountingCertificate
  refine {
    edgeVertex := fun edge => (Identity.equivFin edge.1).elim0
    componentRoot := fun component => Quotient.out component
    edgeVertex_injective := ?_
    componentRoot_component := ?_
    edgeVertex_ne_componentRoot := ?_ }
  · intro edge
    exact (Identity.equivFin edge.1).elim0
  · intro component
    exact Quotient.out_eq component
  · intro edge
    exact (Identity.equivFin edge.1).elim0

private theorem crossSlot_exact :
    Definition57ExactIsFRepresentativeAtRoot { Lambda := 2, Gamma := 1 } 1 {1, 2}
      crossSlotMolecule := by
  refine ⟨⟨by omega, ⟨rfl, rfl⟩, crossSlot_rootLabels,
    crossSlot_componentRoot, crossSlot_clusterBounds, crossSlot_forest⟩, ?_⟩
  intro component
  rw [definition57ExactComponentClusterNumber_eq_one_of_isCMolecule
    crossSlotMolecule crossSlot_isC component]
  norm_num

/-- An actual first-layer current-model marked exact-F representative with
two empty root lines, empty previous marking, and one cross-component link. -/
def definition514CrossSlotInitialLinkMarkedWitness :
    Definition514MarkedExactFAtRoot { Lambda := 2, Gamma := 1 } 1 {1, 2} where
  molecule := ⟨crossSlotMolecule, crossSlot_exact⟩
  previousLabels := ∅
  previousLabels_subset := Finset.empty_subset _

private theorem crossSlot_residual_empty :
    definition514CanonicalResidualComponents crossSlotMolecule ∅ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro component member
  have absent := (definition514CanonicalResidual_discarded_iff_single
    definition514CrossSlotInitialLinkMarkedWitness.molecule ∅ component).mpr (by
      refine ⟨?_, ?_⟩
      · intro line _
        exact Finset.notMem_empty _
      · obtain ⟨root, isRoot, owner⟩ := crossSlot_componentRoot component
        refine ⟨root, ⟨isRoot, owner⟩, ?_⟩
        intro other otherRoot
        exact crossSlot_componentLine_injective (otherRoot.2.trans owner.symm))
  exact absent member

/-- The actual singleton link carrier contains a link retained by no
canonical residual/single-root slot of this unrestricted marked witness. -/
theorem definition514CrossSlotInitialLinkMarkedWitness_has_uncovered_link :
    ∃ link : definition514CrossSlotInitialLinkMarkedWitness.molecule.1.data.incidence.Link,
      ∀ part : Option (Definition514SingleRoot
          definition514CrossSlotInitialLinkMarkedWitness.molecule
          definition514CrossSlotInitialLinkMarkedWitness.previousLabels),
        ¬ (definition514CrossSlotInitialLinkMarkedWitness.molecule.1.data).InitialLinkInternalToMoleculeComponents
            (definition514ActualComponentSet
              definition514CrossSlotInitialLinkMarkedWitness.molecule
              definition514CrossSlotInitialLinkMarkedWitness.previousLabels part) link := by
  refine ⟨Identity.equivFin.symm (0 : Fin 1), ?_⟩
  intro part internal
  have first := internal crossSlotFirstEnd (Sym2.mem_mk_left _ _)
  have second := internal crossSlotSecondEnd (Sym2.mem_mk_right _ _)
  cases part with
  | none =>
      change crossSlotRaw.moleculeComponentOfEdge crossSlotFirstEnd.1 ∈
        definition514CanonicalResidualComponents crossSlotMolecule ∅ at first
      rw [crossSlot_residual_empty] at first
      exact Finset.notMem_empty _ first
  | some root =>
      change crossSlotRaw.moleculeComponentOfEdge crossSlotFirstEnd.1 ∈
        {definition57ExactComponentOfLine crossSlotMolecule root.1} at first
      change crossSlotRaw.moleculeComponentOfEdge crossSlotSecondEnd.1 ∈
        {definition57ExactComponentOfLine crossSlotMolecule root.1} at second
      have edgesEqual := crossSlot_componentEdge_injective
        ((Finset.mem_singleton.mp first).trans (Finset.mem_singleton.mp second).symm)
      have indicesEqual : (0 : Fin 2) = 1 := congrArg Identity.equivFin edgesEqual
      exact (by decide : (0 : Fin 2) ≠ 1) indicesEqual

end

end Boltzmann.HardSphere
