module

public import Boltzmann.HardSphere.ExactPenrosePhysicalOneLayerCarriers
public import Boltzmann.HardSphere.CMoleculeExactClusterRecollision
public import Boltzmann.HardSphere.ExactDefinition57Definition320RegularFBaseBridge
public import Boltzmann.Molecule.RootDescentLabels

/-!
# A kernel-checked one-collision molecule with a fixed bottom end

The four literal one-port ends and two oriented particle lines are built
explicitly. All finite computations are kernel-reduced. This construction
will be used to test the exact consumed-end boundary; no gluing failure or
qualifying sequence is asserted merely from the raw incidence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.SingleCollisionFixedEnd

open Boltzmann.Molecule
open Boltzmann.Combinatorics

noncomputable section

private def raw : RawIncidence where
  atomCount := 1
  edgeCount := 4
  portCount := 4
  lineCount := 2
  linkCount := 0
  atomKind _ := .C
  edgeForm edge :=
    if edge.val.val = 0 then .nonemptyEnd .fixed else .nonemptyEnd .free
  portEdge port := ⟨port.val⟩
  portAtom _ := ⟨⟨0, by omega⟩⟩
  portSide port := if port.val.val % 2 = 0 then .bottom else .top
  lineOfEdge edge := ⟨⟨edge.val.val / 2, by omega⟩⟩

private def atom0 : raw.Atom := ⟨⟨0, by change 0 < 1; omega⟩⟩
private def edge0 : raw.Edge := ⟨⟨0, by change 0 < 4; omega⟩⟩
private def edge1 : raw.Edge := ⟨⟨1, by change 1 < 4; omega⟩⟩
private def edge2 : raw.Edge := ⟨⟨2, by change 2 < 4; omega⟩⟩
private def edge3 : raw.Edge := ⟨⟨3, by change 3 < 4; omega⟩⟩
private def port0 : raw.Port := ⟨⟨0, by change 0 < 4; omega⟩⟩
private def port1 : raw.Port := ⟨⟨1, by change 1 < 4; omega⟩⟩
private def port2 : raw.Port := ⟨⟨2, by change 2 < 4; omega⟩⟩
private def port3 : raw.Port := ⟨⟨3, by change 3 < 4; omega⟩⟩
private def line0 : raw.Line := ⟨⟨0, by change 0 < 2; omega⟩⟩
private def line1 : raw.Line := ⟨⟨1, by change 1 < 2; omega⟩⟩

private theorem lineEnds : raw.LineEndWellFormed := by
  constructor <;> rintro ⟨line⟩ <;> fin_cases line <;> decide

private def bottom0 : raw.BottomEnd := ⟨edge0, by
  change edge0 ∈ raw.bottomEndEdges
  decide⟩
private def bottom2 : raw.BottomEnd := ⟨edge2, by
  change edge2 ∈ raw.bottomEndEdges
  decide⟩
private def top1 : raw.TopEnd := ⟨edge1, by
  change edge1 ∈ raw.topEndEdges
  decide⟩
private def top3 : raw.TopEnd := ⟨edge3, by
  change edge3 ∈ raw.topEndEdges
  decide⟩

private theorem lineEnds_bottom0 : (lineEnds.bottomEndOf line0).1 = edge0 := by
  have h := lineEnds.bottomEndOf_lineOfEdge bottom0
  exact congrArg Subtype.val h

private theorem lineEnds_bottom1 : (lineEnds.bottomEndOf line1).1 = edge2 := by
  have h := lineEnds.bottomEndOf_lineOfEdge bottom2
  exact congrArg Subtype.val h

private theorem lineEnds_top0 : (lineEnds.topEndOf line0).1 = edge1 := by
  have h := lineEnds.topEndOf_lineOfEdge top1
  exact congrArg Subtype.val h

private theorem lineEnds_top1 : (lineEnds.topEndOf line1).1 = edge3 := by
  have h := lineEnds.topEndOf_lineOfEdge top3
  exact congrArg Subtype.val h

private theorem serial01 : raw.SerialAt atom0 edge0 edge1 := by
  rw [raw.serialAt_iff, raw.edgeAtAtomOnSide_iff,
    raw.edgeAtAtomOnSide_iff]
  exact ⟨⟨port0, rfl, rfl, rfl⟩, ⟨port1, rfl, rfl, rfl⟩, rfl⟩

private theorem serial23 : raw.SerialAt atom0 edge2 edge3 := by
  rw [raw.serialAt_iff, raw.edgeAtAtomOnSide_iff,
    raw.edgeAtAtomOnSide_iff]
  exact ⟨⟨port2, rfl, rfl, rfl⟩, ⟨port3, rfl, rfl, rfl⟩, rfl⟩

private theorem linePath : raw.LinePathWellFormed where
  bondOrientation := by
    constructor <;> rintro ⟨edge⟩ hedge <;>
      fin_cases edge <;> simp [raw] at hedge
  nonemptyEndArity := by
    intro edge status hedge
    rcases edge with ⟨edge⟩
    fin_cases edge <;> decide
  emptyEndArity := by
    intro edge hedge
    rcases edge with ⟨edge⟩
    fin_cases edge <;> simp [raw] at hedge
  lineEnds := lineEnds
  formsPath := by
    intro line
    have hline : line = line0 ∨ line = line1 := by
      rcases line with ⟨line⟩
      fin_cases line
      · left
        apply congrArg Identity.mk
        apply Fin.ext
        rfl
      · right
        apply congrArg Identity.mk
        apply Fin.ext
        rfl
    rcases hline with rfl | rfl
    · unfold RawIncidence.FormsOrientedLinePath
      rw [lineEnds_bottom0, lineEnds_top0]
      right
      refine ⟨by decide, by decide, atom0,
        .finish serial01, by decide, by decide, ?_⟩
      decide
    · unfold RawIncidence.FormsOrientedLinePath
      rw [lineEnds_bottom1, lineEnds_top1]
      right
      refine ⟨by decide, by decide, atom0,
        .finish serial23, by decide, by decide, ?_⟩
      decide

def singleCollisionFixedBottomBounds (layer : ℕ) : LayerBounds where
  ellLo := layer
  ellHi := layer
  nonempty := le_rfl

private def layers (layer : ℕ) : LayerData raw where
  bounds := singleCollisionFixedBottomBounds layer
  atomLayer _ := (singleCollisionFixedBottomBounds layer).top
  startLayer _ := (singleCollisionFixedBottomBounds layer).bottom
  finishLayer _ := .rootSentinel

private def links : InitialLinkData raw where
  linkEnds link := Fin.elim0 link.val

private def data (layer : ℕ) : MoleculeData where
  incidence := raw
  layers := layers layer
  links := links

private theorem wellFormed (layer : ℕ) : (data layer).WellFormed where
  linePathWellFormed := linePath
  atomsHaveTwoTopPorts := by
    rintro ⟨atom⟩
    fin_cases atom
    change (raw.topPortsAt atom0).card = 2
    decide
  atomsHaveTwoBottomPorts := by
    rintro ⟨atom⟩
    fin_cases atom
    change (raw.bottomPortsAt atom0).card = 2
    decide
  parentAcyclic := by
    intro atom path
    have noParent : ∀ {parent child : raw.Atom}, ¬ raw.Parent parent child := by
      rintro parent child ⟨bond, hbond, _⟩
      rcases bond with ⟨bond⟩
      fin_cases bond <;> simp [raw] at hbond
    cases path with
    | single step => exact noParent step
    | tail _ step => exact noParent step
  layerWellFormed := by
    constructor
    · intro parent child _
      rfl
    · intro atom line _
      exact ⟨le_rfl, trivial⟩
  initialLinkWellFormed := by
    constructor
    · intro first
      exact Fin.elim0 first.val
    · intro link
      exact Fin.elim0 link.val
    · intro link
      exact Fin.elim0 link.val

private def labels : LineLabeling raw ℕ where
  toEmbedding :=
    ⟨fun line ↦ line.val.val + 1, by
      intro first second equal
      apply congrArg Identity.mk
      apply Fin.ext
      exact Nat.add_right_cancel equal⟩

/-- The actual well-formed single-C molecule at the chosen absolute layer. -/
def singleCollisionFixedBottomMolecule (layer : ℕ) : LabeledMolecule where
  data := data layer
  wellFormed := wellFormed layer
  labels := labels


private theorem isC (layer : ℕ) :
    (singleCollisionFixedBottomMolecule layer).data.IsCMolecule := by
  intro atom
  rfl

private theorem noBondEdge : IsEmpty raw.BondEdge := ⟨by
  rintro ⟨edge, hbond⟩
  rcases edge with ⟨edge⟩
  fin_cases edge <;> simp [raw] at hbond⟩

private theorem recollisionNumber_eq_zero (A : Finset raw.Atom) :
    raw.recollisionNumber linePath.bondOrientation A = 0 := by
  classical
  have hbonds : raw.bondNumberWithin linePath.bondOrientation A = 0 := by
    unfold RawIncidence.bondNumberWithin
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro bond _
    exact noBondEdge.false bond
  have hcomponents : raw.bondComponentNumber A ≤ A.card := by
    unfold RawIncidence.bondComponentNumber
    rw [← raw.card_atomIn A]
    apply Fintype.card_le_of_surjective (raw.atomBondComponent A)
    intro component
    exact ⟨Quotient.out component, Quotient.out_eq component⟩
  have hnonneg := raw.recollisionNumber_nonneg linePath.bondOrientation A
  rw [RawIncidence.recollisionNumber, hbonds] at hnonneg ⊢
  omega

private theorem exactClusterRecollisionNumber_eq_zero (layer : ℕ)
    (cluster : Definition57ExactCluster (singleCollisionFixedBottomMolecule layer)) :
    definition57ExactClusterRecollisionNumber
      (singleCollisionFixedBottomMolecule layer) cluster = 0 := by
  rw [definition57ExactClusterRecollisionNumber_eq_component_of_isCMolecule
    (singleCollisionFixedBottomMolecule layer) (isC layer) cluster]
  exact recollisionNumber_eq_zero _

private theorem isForest_of_isEmptyEdge
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge] [IsEmpty Edge]
    (G : FiniteUndirectedMultigraph Vertex Edge) : G.IsForest := by
  apply G.isForest_of_accountingCertificate
  exact
    { edgeVertex := fun edge ↦ isEmptyElim edge
      componentRoot := G.componentRepresentative
      edgeVertex_injective := fun edge ↦ isEmptyElim edge
      componentRoot_component := by
        intro component
        change Quotient.mk G.componentSetoid (Quotient.out component) = component
        exact Quotient.out_eq component
      edgeVertex_ne_componentRoot := fun edge ↦ isEmptyElim edge }

private theorem exactClusterGraphIsForest (layer : ℕ) :
    Definition57ExactClusterGraphIsForest
      (singleCollisionFixedBottomMolecule layer) := by
  letI : IsEmpty raw.OAtom := ⟨by
    rintro ⟨atom, hO⟩
    have hC := isC layer atom
    change raw.atomKind atom = .C at hC
    rw [hC] at hO
    cases hO⟩
  exact isForest_of_isEmptyEdge
    (raw.deletedClusterGraph (wellFormed layer).atomsHaveTwoBottomPorts)

/-- Both literal labels, and no others, are roots at EVERY chosen layer. -/
theorem singleCollisionFixedBottomMolecule_rootLabelSet (layer : ℕ) :
    (singleCollisionFixedBottomMolecule layer).labels.rootLabelSet
      (singleCollisionFixedBottomMolecule layer).data.layers = Finset.Icc 1 2 := by
  change labels.rootLabelSet (layers 0) = Finset.Icc 1 2
  decide

private theorem everyExactComponentContainsRoot (layer : ℕ)
    (component : Definition57ExactComponent (singleCollisionFixedBottomMolecule layer)) :
    Definition57ExactComponentContainsRoot
      (singleCollisionFixedBottomMolecule layer) component := by
  refine Quotient.inductionOn component ?_
  intro edge
  refine ⟨raw.lineOfEdge edge, rfl, ?_⟩
  change raw.moleculeComponentOfLine lineEnds (raw.lineOfEdge edge) =
    raw.moleculeComponentOfEdge edge
  exact (raw.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    linePath (raw.lineOfEdge edge) edge rfl).symm

/-- This actual fixed-end molecule satisfies EVERY regular Definition-5.7
clause at any positive layer whenever its strict cluster cap permits one
cluster and its particle cap permits two lines. These coincide at Lambda>1. -/
theorem singleCollisionFixedBottomMolecule_isExactFAtRoot
    (parameters : Definition57Parameters) (layer : ℕ)
    (positive : 1 ≤ layer) (cap : 1 < parameters.Lambda) :
    Definition57ExactIsFRepresentativeAtRoot parameters layer (Finset.Icc 1 2)
      (singleCollisionFixedBottomMolecule layer) := by
  constructor
  · refine ⟨positive, ⟨rfl, rfl⟩,
      singleCollisionFixedBottomMolecule_rootLabelSet layer,
      everyExactComponentContainsRoot layer, ?_, exactClusterGraphIsForest layer⟩
    intro cluster
    constructor
    · have bound := definition57ExactClusterParticleNumber_le_lineCount
        (singleCollisionFixedBottomMolecule layer) cluster
      change definition57ExactClusterParticleNumber
        (singleCollisionFixedBottomMolecule layer) cluster ≤ 2 at bound
      omega
    · rw [exactClusterRecollisionNumber_eq_zero]
      simp
  · intro component
    rw [definition57ExactComponentClusterNumber_eq_one_of_isCMolecule
      (singleCollisionFixedBottomMolecule layer) (isC layer) component]
    exact cap

/-- The first actual line, with literal label one. -/
def singleCollisionFixedBottomFirstLine (layer : ℕ) :
    (singleCollisionFixedBottomMolecule layer).data.incidence.Line := line0

/-- The first line is a genuine root, not a physical finish endpoint. -/
theorem singleCollisionFixedBottomFirstLine_isRoot (layer : ℕ) :
    (singleCollisionFixedBottomMolecule layer).data.layers.IsRootLine
      (singleCollisionFixedBottomFirstLine layer) := rfl

private theorem bottom0_form_of_ends (ends : raw.LineEndWellFormed) :
    raw.edgeForm (ends.bottomEndOf line0).1 = .nonemptyEnd .fixed :=
  congrArg raw.edgeForm (congrArg Subtype.val (ends.bottomEndOf_lineOfEdge bottom0))

private theorem top0_form_of_ends (ends : raw.LineEndWellFormed) :
    raw.edgeForm (ends.topEndOf line0).1 = .nonemptyEnd .free :=
  congrArg raw.edgeForm (congrArg Subtype.val (ends.topEndOf_lineOfEdge top1))

/-- Its unique bottom end is literally FIXED. -/
theorem singleCollisionFixedBottomFirstLine_bottomForm (layer : ℕ) :
    (singleCollisionFixedBottomMolecule layer).data.incidence.edgeForm
      ((singleCollisionFixedBottomMolecule layer).wellFormed.lineEndWellFormed.bottomEndOf
        (singleCollisionFixedBottomFirstLine layer)).1 = .nonemptyEnd .fixed := by
  let ends : raw.LineEndWellFormed := (wellFormed layer).lineEndWellFormed
  dsimp only [singleCollisionFixedBottomMolecule,
    singleCollisionFixedBottomFirstLine, data]
  with_reducible exact bottom0_form_of_ends ends

/-- The same line's unique top end is a genuine free nonempty end. -/
theorem singleCollisionFixedBottomFirstLine_topForm (layer : ℕ) :
    (singleCollisionFixedBottomMolecule layer).data.incidence.edgeForm
      ((singleCollisionFixedBottomMolecule layer).wellFormed.lineEndWellFormed.topEndOf
        (singleCollisionFixedBottomFirstLine layer)).1 = .nonemptyEnd .free := by
  let ends : raw.LineEndWellFormed := (wellFormed layer).lineEndWellFormed
  dsimp only [singleCollisionFixedBottomMolecule,
    singleCollisionFixedBottomFirstLine, data]
  with_reducible exact top0_form_of_ends ends

/-- Exact regular membership does not imply Definition-3.2 fullness. -/
theorem singleCollisionFixedBottomMolecule_notFull (layer : ℕ) :
    ¬ (singleCollisionFixedBottomMolecule layer).data.IsFull := by
  intro full
  have excluded := raw.isFull_iff_no_fixedEnd.mp full edge0
  exact excluded rfl


private theorem twoLinesConnected :
    raw.LinesConnectedVia raw.atomFinset line0 line1 := by
  refine ⟨atom0, atom0, raw.mem_atomFinset atom0, raw.mem_atomFinset atom0,
    ?_, ?_, Relation.EqvGen.refl _⟩
  · rw [raw.atomOnLine_iff]
    exact ⟨port0, rfl, rfl⟩
  · rw [raw.atomOnLine_iff]
    exact ⟨port2, rfl, rfl⟩

/-- Each of the two roots meets the other through the actual collision
atom, so root descent into the EMPTY initial support is genuine. -/
theorem singleCollisionFixedBottomMolecule_rootDescendsEmpty (layer : ℕ) :
    Definition514RootDescendsIntoLabels
      (singleCollisionFixedBottomMolecule layer) ∅ := by
  refine ⟨Finset.empty_subset _, ?_⟩
  intro root _
  rcases root with ⟨root⟩
  fin_cases root
  · refine Or.inl ⟨line1, ?_, ?_, twoLinesConnected⟩
    · change line1 ∈ (layers 0).rootLines
      decide
    · change line1 ≠ line0
      decide
  · refine Or.inl ⟨line0, ?_, ?_, raw.linesConnectedVia_symm _ twoLinesConnected⟩
    · change line0 ∈ (layers 0).rootLines
      decide
    · change line0 ≠ line1
      decide

/-- The displayed first line keeps literal label one. -/
theorem singleCollisionFixedBottomFirstLine_label (layer : ℕ) :
    (singleCollisionFixedBottomMolecule layer).labels
      (singleCollisionFixedBottomFirstLine layer) = 1 := rfl

/-- The explicit construction has no initial links at any layer. -/
theorem singleCollisionFixedBottomMolecule_linkCount (layer : ℕ) :
    (singleCollisionFixedBottomMolecule layer).data.incidence.linkCount = 0 := rfl

end

end Boltzmann.HardSphere.SingleCollisionFixedEnd
