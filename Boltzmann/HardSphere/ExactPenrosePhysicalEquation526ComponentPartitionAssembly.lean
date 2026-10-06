module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526PaperRootFaithfulness
public import Boltzmann.Molecule.DisjointUnionNaturality

/-!
# Component-partition assembly for physical equation (5.26)

A physical equation-(5.26) split stores realized restrictions to the retained
and discarded complete components of its created target.  Those component
sets are complementary, and the physical source, target, and restrictions
have no initial links.  The stored carrier equivalences and preservation laws
therefore assemble into a physical isomorphism from the target to the literal
disjoint union of its two raw restrictions.

This structural recombination needs no paper-root hypothesis.  Paper roots are
used only by the downstream faithfulness reduction to prevent information loss
under external rerooting.  Consequently this module proves injectivity of the
paper-root restricted forward map, but it does not prove pair surjectivity or
physical canonical reconstruction and makes no claim of a complete
equation-(5.26) bijection.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def ComponentsComplementary
    (source : MoleculeData)
    (left right : Finset source.incidence.MoleculeComponent) : Prop :=
  ∀ component, component ∈ right ↔ component ∉ left

private def predicatePartitionEquiv {α : Type*}
    (left right : α → Prop) [DecidablePred left]
    (right_iff : ∀ value, right value ↔ ¬ left value) :
    α ≃ {value // left value} ⊕ {value // right value} :=
  (Equiv.sumCompl left).symm |>.trans
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight (fun value ↦ (right_iff value).symm)))

@[simp]
private theorem predicatePartitionEquiv_apply_of_left {α : Type*}
    (left right : α → Prop) [DecidablePred left]
    (right_iff : ∀ value, right value ↔ ¬ left value)
    (value : α) (hleft : left value) :
    predicatePartitionEquiv left right right_iff value =
      Sum.inl ⟨value, hleft⟩ := by
  simp [predicatePartitionEquiv, Equiv.sumCompl, hleft]

@[simp]
private theorem predicatePartitionEquiv_apply_of_right {α : Type*}
    (left right : α → Prop) [DecidablePred left]
    (right_iff : ∀ value, right value ↔ ¬ left value)
    (value : α) (hright : right value) :
    predicatePartitionEquiv left right right_iff value =
      Sum.inr ⟨value, hright⟩ := by
  have hnotLeft := (right_iff value).mp hright
  simp [predicatePartitionEquiv, Equiv.sumCompl, hnotLeft]
  apply Subtype.ext
  rfl

private theorem edgeInComponents_iff_not_left
    {source : MoleculeData}
    {left right : Finset source.incidence.MoleculeComponent}
    (complementary : ComponentsComplementary source left right)
    (edge : source.incidence.Edge) :
    source.EdgeInMoleculeComponents right edge ↔
      ¬ source.EdgeInMoleculeComponents left edge := by
  unfold MoleculeData.EdgeInMoleculeComponents
  exact complementary _

private theorem portInComponents_iff_not_left
    {source : MoleculeData}
    {left right : Finset source.incidence.MoleculeComponent}
    (complementary : ComponentsComplementary source left right)
    (port : source.incidence.Port) :
    source.PortInMoleculeComponents right port ↔
      ¬ source.PortInMoleculeComponents left port := by
  unfold MoleculeData.PortInMoleculeComponents
  exact edgeInComponents_iff_not_left complementary _

private theorem lineInComponents_iff_not_left
    {source : MoleculeData}
    (hsource : source.WellFormed)
    {left right : Finset source.incidence.MoleculeComponent}
    (complementary : ComponentsComplementary source left right)
    (line : source.incidence.Line) :
    source.LineInMoleculeComponents hsource.lineEndWellFormed right line ↔
      ¬ source.LineInMoleculeComponents hsource.lineEndWellFormed left line := by
  unfold MoleculeData.LineInMoleculeComponents
  exact complementary _

private theorem atomInComponents_iff_not_left
    {source : MoleculeData}
    (hsource : source.WellFormed)
    {left right : Finset source.incidence.MoleculeComponent}
    (complementary : ComponentsComplementary source left right)
    (atom : source.incidence.Atom) :
    source.AtomInMoleculeComponents right atom ↔
      ¬ source.AtomInMoleculeComponents left atom := by
  constructor
  · rintro ⟨rightEdge, rightSide, rightMem, rightIncidence⟩
      ⟨leftEdge, leftSide, leftMem, leftIncidence⟩
    have same : source.incidence.SameMoleculeComponent rightEdge leftEdge :=
      Relation.EqvGen.rel _ _
        ⟨atom, rightSide, leftSide, rightIncidence, leftIncidence⟩
    have componentEq :
        source.incidence.moleculeComponentOfEdge rightEdge =
          source.incidence.moleculeComponentOfEdge leftEdge :=
      (source.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr same
    have rightNotMem :
        source.incidence.moleculeComponentOfEdge rightEdge ∉ left :=
      (complementary _).mp rightMem
    exact rightNotMem (componentEq ▸ leftMem)
  · intro notLeft
    let ports := source.incidence.bottomPortPair
      hsource.atomsHaveTwoBottomPorts atom
    let edge := source.incidence.portEdge ports.first
    have incidence : source.incidence.EdgeAtAtomOnSide atom .bottom edge :=
      source.incidence.edgeAtAtomOnBottom_portEdge ports.first_mem
    have edgeNotLeft :
        ¬ source.EdgeInMoleculeComponents left edge := by
      intro edgeLeft
      exact notLeft ⟨edge, .bottom, edgeLeft, incidence⟩
    exact ⟨edge, .bottom,
      (edgeInComponents_iff_not_left complementary edge).mpr edgeNotLeft,
      incidence⟩

private theorem split_componentsComplementary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    ComponentsComplementary split.source.2.2.1.data
      (split.trace.targetRetainedComponents s_le_N)
      (split.trace.targetDiscardedComponents s_le_N) := by
  intro component
  exact split.trace.mem_targetDiscardedComponents_iff s_le_N component

/-- The two raw component restrictions have the same layer bounds. -/
private theorem definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    split.realization.retained.data.layers.bounds =
      split.realization.discarded.data.layers.bounds :=
  split.realization.retainedRestriction.bounds_eq.symm.trans
    split.realization.discardedRestriction.bounds_eq

/-- The literal raw gluing candidate, before external retained rerooting. -/
def definition510Equation526PhysicalSplit_rawGluedCandidate
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) : LabeledMolecule :=
  LabeledMolecule.disjointUnion
    split.realization.retained split.realization.discarded
    (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
      split)
    split.realization.retainedLabelSet_disjoint_discardedLabelSet

private theorem split_atomPartition_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (atom : split.source.2.2.1.data.incidence.Atom) :
    atom ∈ split.source.2.2.1.data.atomsInMoleculeComponents
          (split.trace.targetDiscardedComponents s_le_N) ↔
      atom ∉ split.source.2.2.1.data.atomsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N) := by
  rw [split.source.2.2.1.data.mem_atomsInMoleculeComponents_iff,
    split.source.2.2.1.data.mem_atomsInMoleculeComponents_iff]
  exact atomInComponents_iff_not_left split.source.2.2.1.wellFormed
    (split_componentsComplementary split) atom

private theorem split_edgePartition_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (edge : split.source.2.2.1.data.incidence.Edge) :
    edge ∈ split.source.2.2.1.data.edgesInMoleculeComponents
          (split.trace.targetDiscardedComponents s_le_N) ↔
      edge ∉ split.source.2.2.1.data.edgesInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N) := by
  rw [split.source.2.2.1.data.mem_edgesInMoleculeComponents_iff,
    split.source.2.2.1.data.mem_edgesInMoleculeComponents_iff]
  exact edgeInComponents_iff_not_left
    (split_componentsComplementary split) edge

private theorem split_portPartition_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (port : split.source.2.2.1.data.incidence.Port) :
    port ∈ split.source.2.2.1.data.portsInMoleculeComponents
          (split.trace.targetDiscardedComponents s_le_N) ↔
      port ∉ split.source.2.2.1.data.portsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N) := by
  rw [split.source.2.2.1.data.mem_portsInMoleculeComponents_iff,
    split.source.2.2.1.data.mem_portsInMoleculeComponents_iff]
  exact portInComponents_iff_not_left
    (split_componentsComplementary split) port

private theorem split_linePartition_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (line : split.source.2.2.1.data.incidence.Line) :
    line ∈ split.source.2.2.1.data.linesInMoleculeComponents
          split.source.2.2.1.wellFormed.lineEndWellFormed
          (split.trace.targetDiscardedComponents s_le_N) ↔
      line ∉ split.source.2.2.1.data.linesInMoleculeComponents
          split.source.2.2.1.wellFormed.lineEndWellFormed
          (split.trace.targetRetainedComponents s_le_N) := by
  rw [split.source.2.2.1.data.mem_linesInMoleculeComponents_iff,
    split.source.2.2.1.data.mem_linesInMoleculeComponents_iff]
  exact lineInComponents_iff_not_left split.source.2.2.1.wellFormed
    (split_componentsComplementary split) line

/-! ## Carrier equivalences supplied by the component complement -/

private def splitAtomEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    split.source.2.2.1.data.incidence.Atom ≃
      (definition510Equation526PhysicalSplit_rawGluedCandidate
        split).data.incidence.Atom :=
  (predicatePartitionEquiv
      (fun atom ↦ atom ∈
        split.source.2.2.1.data.atomsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N))
      (fun atom ↦ atom ∈
        split.source.2.2.1.data.atomsInMoleculeComponents
          (split.trace.targetDiscardedComponents s_le_N))
      (split_atomPartition_iff split)).trans
    ((Equiv.sumCongr split.realization.retainedRestriction.atomEquiv
      split.realization.discardedRestriction.atomEquiv).trans
        (RawIncidence.disjointUnionAtomEquiv
          split.realization.retained.data.incidence
          split.realization.discarded.data.incidence))

private def splitEdgeEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    split.source.2.2.1.data.incidence.Edge ≃
      (definition510Equation526PhysicalSplit_rawGluedCandidate
        split).data.incidence.Edge :=
  (predicatePartitionEquiv
      (fun edge ↦ edge ∈
        split.source.2.2.1.data.edgesInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N))
      (fun edge ↦ edge ∈
        split.source.2.2.1.data.edgesInMoleculeComponents
          (split.trace.targetDiscardedComponents s_le_N))
      (split_edgePartition_iff split)).trans
    ((Equiv.sumCongr split.realization.retainedRestriction.edgeEquiv
      split.realization.discardedRestriction.edgeEquiv).trans
        (RawIncidence.disjointUnionEdgeEquiv
          split.realization.retained.data.incidence
          split.realization.discarded.data.incidence))

private def splitPortEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    split.source.2.2.1.data.incidence.Port ≃
      (definition510Equation526PhysicalSplit_rawGluedCandidate
        split).data.incidence.Port :=
  (predicatePartitionEquiv
      (fun port ↦ port ∈
        split.source.2.2.1.data.portsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N))
      (fun port ↦ port ∈
        split.source.2.2.1.data.portsInMoleculeComponents
          (split.trace.targetDiscardedComponents s_le_N))
      (split_portPartition_iff split)).trans
    ((Equiv.sumCongr split.realization.retainedRestriction.portEquiv
      split.realization.discardedRestriction.portEquiv).trans
        (RawIncidence.disjointUnionPortEquiv
          split.realization.retained.data.incidence
          split.realization.discarded.data.incidence))

private def splitLineEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    split.source.2.2.1.data.incidence.Line ≃
      (definition510Equation526PhysicalSplit_rawGluedCandidate
        split).data.incidence.Line :=
  (predicatePartitionEquiv
      (fun line ↦ line ∈
        split.source.2.2.1.data.linesInMoleculeComponents
          split.source.2.2.1.wellFormed.lineEndWellFormed
          (split.trace.targetRetainedComponents s_le_N))
      (fun line ↦ line ∈
        split.source.2.2.1.data.linesInMoleculeComponents
          split.source.2.2.1.wellFormed.lineEndWellFormed
          (split.trace.targetDiscardedComponents s_le_N))
      (split_linePartition_iff split)).trans
    ((Equiv.sumCongr split.realization.retainedRestriction.lineEquiv
      split.realization.discardedRestriction.lineEquiv).trans
        (RawIncidence.disjointUnionLineEquiv
          split.realization.retained.data.incidence
          split.realization.discarded.data.incidence))

private def splitLinkEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    split.source.2.2.1.data.incidence.Link ≃
      (definition510Equation526PhysicalSplit_rawGluedCandidate
        split).data.incidence.Link := by
  apply Fintype.equivOfCardEq
  simp only [Identity.card]
  change split.source.2.2.1.data.incidence.linkCount =
    split.realization.retained.data.incidence.linkCount +
      split.realization.discarded.data.incidence.linkCount
  have hretained := split.retainedWithExternalRoots_linkCount_eq_zero
  change split.realization.retained.data.incidence.linkCount = 0 at hretained
  rw [split.target_linkCount_eq_zero, hretained,
    split.discarded_linkCount_eq_zero]

@[simp]
private theorem splitAtomEquiv_apply_of_retained
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (atom : split.source.2.2.1.data.incidence.Atom)
    (hretained : atom ∈
      split.source.2.2.1.data.atomsInMoleculeComponents
        (split.trace.targetRetainedComponents s_le_N)) :
    splitAtomEquiv split atom =
      RawIncidence.inlAtom
        split.realization.retained.data.incidence
        split.realization.discarded.data.incidence
        (split.realization.retainedRestriction.atomEquiv
          ⟨atom, hretained⟩) := by
  simp [splitAtomEquiv, hretained, RawIncidence.inlAtom]
  rfl

@[simp]
private theorem splitAtomEquiv_apply_of_discarded
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (atom : split.source.2.2.1.data.incidence.Atom)
    (hdiscarded : atom ∈
      split.source.2.2.1.data.atomsInMoleculeComponents
        (split.trace.targetDiscardedComponents s_le_N)) :
    splitAtomEquiv split atom =
      RawIncidence.inrAtom
        split.realization.retained.data.incidence
        split.realization.discarded.data.incidence
        (split.realization.discardedRestriction.atomEquiv
          ⟨atom, hdiscarded⟩) := by
  simp [splitAtomEquiv, hdiscarded, RawIncidence.inrAtom]
  rfl

@[simp]
private theorem splitEdgeEquiv_apply_of_retained
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (edge : split.source.2.2.1.data.incidence.Edge)
    (hretained : edge ∈
      split.source.2.2.1.data.edgesInMoleculeComponents
        (split.trace.targetRetainedComponents s_le_N)) :
    splitEdgeEquiv split edge =
      RawIncidence.inlEdge
        split.realization.retained.data.incidence
        split.realization.discarded.data.incidence
        (split.realization.retainedRestriction.edgeEquiv
          ⟨edge, hretained⟩) := by
  simp [splitEdgeEquiv, hretained, RawIncidence.inlEdge]
  rfl

@[simp]
private theorem splitEdgeEquiv_apply_of_discarded
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (edge : split.source.2.2.1.data.incidence.Edge)
    (hdiscarded : edge ∈
      split.source.2.2.1.data.edgesInMoleculeComponents
        (split.trace.targetDiscardedComponents s_le_N)) :
    splitEdgeEquiv split edge =
      RawIncidence.inrEdge
        split.realization.retained.data.incidence
        split.realization.discarded.data.incidence
        (split.realization.discardedRestriction.edgeEquiv
          ⟨edge, hdiscarded⟩) := by
  simp [splitEdgeEquiv, hdiscarded, RawIncidence.inrEdge]
  rfl

@[simp]
private theorem splitPortEquiv_apply_of_retained
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (port : split.source.2.2.1.data.incidence.Port)
    (hretained : port ∈
      split.source.2.2.1.data.portsInMoleculeComponents
        (split.trace.targetRetainedComponents s_le_N)) :
    splitPortEquiv split port =
      RawIncidence.inlPort
        split.realization.retained.data.incidence
        split.realization.discarded.data.incidence
        (split.realization.retainedRestriction.portEquiv
          ⟨port, hretained⟩) := by
  simp [splitPortEquiv, hretained, RawIncidence.inlPort]
  rfl

@[simp]
private theorem splitPortEquiv_apply_of_discarded
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (port : split.source.2.2.1.data.incidence.Port)
    (hdiscarded : port ∈
      split.source.2.2.1.data.portsInMoleculeComponents
        (split.trace.targetDiscardedComponents s_le_N)) :
    splitPortEquiv split port =
      RawIncidence.inrPort
        split.realization.retained.data.incidence
        split.realization.discarded.data.incidence
        (split.realization.discardedRestriction.portEquiv
          ⟨port, hdiscarded⟩) := by
  simp [splitPortEquiv, hdiscarded, RawIncidence.inrPort]
  rfl

@[simp]
private theorem splitLineEquiv_apply_of_retained
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (line : split.source.2.2.1.data.incidence.Line)
    (hretained : line ∈
      split.source.2.2.1.data.linesInMoleculeComponents
        split.source.2.2.1.wellFormed.lineEndWellFormed
        (split.trace.targetRetainedComponents s_le_N)) :
    splitLineEquiv split line =
      RawIncidence.inlLine
        split.realization.retained.data.incidence
        split.realization.discarded.data.incidence
        (split.realization.retainedRestriction.lineEquiv
          ⟨line, hretained⟩) := by
  simp [splitLineEquiv, hretained, RawIncidence.inlLine]
  rfl

@[simp]
private theorem splitLineEquiv_apply_of_discarded
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (line : split.source.2.2.1.data.incidence.Line)
    (hdiscarded : line ∈
      split.source.2.2.1.data.linesInMoleculeComponents
        split.source.2.2.1.wellFormed.lineEndWellFormed
        (split.trace.targetDiscardedComponents s_le_N)) :
    splitLineEquiv split line =
      RawIncidence.inrLine
        split.realization.retained.data.incidence
        split.realization.discarded.data.incidence
        (split.realization.discardedRestriction.lineEquiv
          ⟨line, hdiscarded⟩) := by
  simp [splitLineEquiv, hdiscarded, RawIncidence.inrLine]
  rfl

/-! ## Incidence assembly -/

private def splitRawIncidenceIso
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    RawIncidenceIso split.source.2.2.1.data.incidence
      (definition510Equation526PhysicalSplit_rawGluedCandidate
        split).data.incidence where
  atomEquiv := splitAtomEquiv split
  edgeEquiv := splitEdgeEquiv split
  portEquiv := splitPortEquiv split
  lineEquiv := splitLineEquiv split
  linkEquiv := splitLinkEquiv split
  atomKind_map atom := by
    change (RawIncidence.disjointUnion
      split.realization.retained.data.incidence
      split.realization.discarded.data.incidence).atomKind
        (splitAtomEquiv split atom) =
      split.source.2.2.1.data.incidence.atomKind atom
    by_cases hretained : atom ∈
        split.source.2.2.1.data.atomsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N)
    · rw [splitAtomEquiv_apply_of_retained split atom hretained,
        RawIncidence.disjointUnion_atomKind_inl,
        split.realization.retainedRestriction.atomKind_map]
    · have hdiscarded := (split_atomPartition_iff split atom).mpr hretained
      rw [splitAtomEquiv_apply_of_discarded split atom hdiscarded,
        RawIncidence.disjointUnion_atomKind_inr,
        split.realization.discardedRestriction.atomKind_map]
  edgeForm_map edge := by
    change (RawIncidence.disjointUnion
      split.realization.retained.data.incidence
      split.realization.discarded.data.incidence).edgeForm
        (splitEdgeEquiv split edge) =
      split.source.2.2.1.data.incidence.edgeForm edge
    by_cases hretained : edge ∈
        split.source.2.2.1.data.edgesInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N)
    · rw [splitEdgeEquiv_apply_of_retained split edge hretained,
        RawIncidence.disjointUnion_edgeForm_inl,
        split.realization.retainedRestriction.edgeForm_map]
    · have hdiscarded := (split_edgePartition_iff split edge).mpr hretained
      rw [splitEdgeEquiv_apply_of_discarded split edge hdiscarded,
        RawIncidence.disjointUnion_edgeForm_inr,
        split.realization.discardedRestriction.edgeForm_map]
  portEdge_map port := by
    change (RawIncidence.disjointUnion
      split.realization.retained.data.incidence
      split.realization.discarded.data.incidence).portEdge
        (splitPortEquiv split port) =
      splitEdgeEquiv split
        (split.source.2.2.1.data.incidence.portEdge port)
    by_cases hretained : port ∈
        split.source.2.2.1.data.portsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N)
    · have hedge : split.source.2.2.1.data.incidence.portEdge port ∈
          split.source.2.2.1.data.edgesInMoleculeComponents
            (split.trace.targetRetainedComponents s_le_N) := by
        rw [split.source.2.2.1.data.mem_edgesInMoleculeComponents_iff]
        exact (split.source.2.2.1.data.mem_portsInMoleculeComponents_iff
          (split.trace.targetRetainedComponents s_le_N) port).mp hretained
      rw [splitPortEquiv_apply_of_retained split port hretained,
        RawIncidence.disjointUnion_portEdge_inl,
        split.realization.retainedRestriction.portEdge_map,
        splitEdgeEquiv_apply_of_retained split _ hedge]
      apply congrArg
      apply congrArg split.realization.retainedRestriction.edgeEquiv
      apply Subtype.ext
      rfl
    · have hdiscarded := (split_portPartition_iff split port).mpr hretained
      have hedge : split.source.2.2.1.data.incidence.portEdge port ∈
          split.source.2.2.1.data.edgesInMoleculeComponents
            (split.trace.targetDiscardedComponents s_le_N) := by
        rw [split.source.2.2.1.data.mem_edgesInMoleculeComponents_iff]
        exact (split.source.2.2.1.data.mem_portsInMoleculeComponents_iff
          (split.trace.targetDiscardedComponents s_le_N) port).mp hdiscarded
      rw [splitPortEquiv_apply_of_discarded split port hdiscarded,
        RawIncidence.disjointUnion_portEdge_inr,
        split.realization.discardedRestriction.portEdge_map,
        splitEdgeEquiv_apply_of_discarded split _ hedge]
      apply congrArg
      apply congrArg split.realization.discardedRestriction.edgeEquiv
      apply Subtype.ext
      rfl
  portAtom_map port := by
    change (RawIncidence.disjointUnion
      split.realization.retained.data.incidence
      split.realization.discarded.data.incidence).portAtom
        (splitPortEquiv split port) =
      splitAtomEquiv split
        (split.source.2.2.1.data.incidence.portAtom port)
    by_cases hretained : port ∈
        split.source.2.2.1.data.portsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N)
    · let retainedPort : ComponentRestrictionPort split.source.2.2.1.data
          (split.trace.targetRetainedComponents s_le_N) :=
        ⟨port, hretained⟩
      have hatom : split.source.2.2.1.data.incidence.portAtom port ∈
          split.source.2.2.1.data.atomsInMoleculeComponents
            (split.trace.targetRetainedComponents s_le_N) :=
        retainedPort.atom.2
      rw [splitPortEquiv_apply_of_retained split port hretained,
        RawIncidence.disjointUnion_portAtom_inl,
        split.realization.retainedRestriction.portAtom_map,
        splitAtomEquiv_apply_of_retained split _ hatom]
      apply congrArg
      apply congrArg split.realization.retainedRestriction.atomEquiv
      apply Subtype.ext
      rfl
    · have hdiscarded := (split_portPartition_iff split port).mpr hretained
      let discardedPort : ComponentRestrictionPort split.source.2.2.1.data
          (split.trace.targetDiscardedComponents s_le_N) :=
        ⟨port, hdiscarded⟩
      have hatom : split.source.2.2.1.data.incidence.portAtom port ∈
          split.source.2.2.1.data.atomsInMoleculeComponents
            (split.trace.targetDiscardedComponents s_le_N) :=
        discardedPort.atom.2
      rw [splitPortEquiv_apply_of_discarded split port hdiscarded,
        RawIncidence.disjointUnion_portAtom_inr,
        split.realization.discardedRestriction.portAtom_map,
        splitAtomEquiv_apply_of_discarded split _ hatom]
      apply congrArg
      apply congrArg split.realization.discardedRestriction.atomEquiv
      apply Subtype.ext
      rfl
  portSide_map port := by
    change (RawIncidence.disjointUnion
      split.realization.retained.data.incidence
      split.realization.discarded.data.incidence).portSide
        (splitPortEquiv split port) =
      split.source.2.2.1.data.incidence.portSide port
    by_cases hretained : port ∈
        split.source.2.2.1.data.portsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N)
    · rw [splitPortEquiv_apply_of_retained split port hretained,
        RawIncidence.disjointUnion_portSide_inl,
        split.realization.retainedRestriction.portSide_map]
    · have hdiscarded := (split_portPartition_iff split port).mpr hretained
      rw [splitPortEquiv_apply_of_discarded split port hdiscarded,
        RawIncidence.disjointUnion_portSide_inr,
        split.realization.discardedRestriction.portSide_map]
  lineOfEdge_map edge := by
    change (RawIncidence.disjointUnion
      split.realization.retained.data.incidence
      split.realization.discarded.data.incidence).lineOfEdge
        (splitEdgeEquiv split edge) =
      splitLineEquiv split
        (split.source.2.2.1.data.incidence.lineOfEdge edge)
    by_cases hretained : edge ∈
        split.source.2.2.1.data.edgesInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N)
    · let retainedEdge : ComponentRestrictionEdge split.source.2.2.1.data
          (split.trace.targetRetainedComponents s_le_N) :=
        ⟨edge, hretained⟩
      have hline : split.source.2.2.1.data.incidence.lineOfEdge edge ∈
          split.source.2.2.1.data.linesInMoleculeComponents
            split.source.2.2.1.wellFormed.lineEndWellFormed
            (split.trace.targetRetainedComponents s_le_N) :=
        (retainedEdge.line split.source.2.2.1.wellFormed).2
      rw [splitEdgeEquiv_apply_of_retained split edge hretained,
        RawIncidence.disjointUnion_lineOfEdge_inl,
        split.realization.retainedRestriction.lineOfEdge_map,
        splitLineEquiv_apply_of_retained split _ hline]
      apply congrArg
      apply congrArg split.realization.retainedRestriction.lineEquiv
      apply Subtype.ext
      rfl
    · have hdiscarded := (split_edgePartition_iff split edge).mpr hretained
      let discardedEdge : ComponentRestrictionEdge split.source.2.2.1.data
          (split.trace.targetDiscardedComponents s_le_N) :=
        ⟨edge, hdiscarded⟩
      have hline : split.source.2.2.1.data.incidence.lineOfEdge edge ∈
          split.source.2.2.1.data.linesInMoleculeComponents
            split.source.2.2.1.wellFormed.lineEndWellFormed
            (split.trace.targetDiscardedComponents s_le_N) :=
        (discardedEdge.line split.source.2.2.1.wellFormed).2
      rw [splitEdgeEquiv_apply_of_discarded split edge hdiscarded,
        RawIncidence.disjointUnion_lineOfEdge_inr,
        split.realization.discardedRestriction.lineOfEdge_map,
        splitLineEquiv_apply_of_discarded split _ hline]
      apply congrArg
      apply congrArg split.realization.discardedRestriction.lineEquiv
      apply Subtype.ext
      rfl

private def splitMoleculeDataIso
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    MoleculeDataIso split.source.2.2.1.data
      (definition510Equation526PhysicalSplit_rawGluedCandidate
        split).data where
  incidenceIso := splitRawIncidenceIso split
  bounds_eq := split.realization.retainedRestriction.bounds_eq
  atomLayer_map atom := by
    change ((MoleculeData.disjointUnionLayers
      split.realization.retained.data
      split.realization.discarded.data
      (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
        split)).atomLayer (splitAtomEquiv split atom)).1 =
      (split.source.2.2.1.data.layers.atomLayer atom).1
    by_cases hretained : atom ∈
        split.source.2.2.1.data.atomsInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N)
    · rw [splitAtomEquiv_apply_of_retained split atom hretained,
        MoleculeData.disjointUnionLayers_atomLayer_inl]
      simpa only [AtomLayer.val_cast] using congrArg Subtype.val
        (split.realization.retainedRestriction.atomLayer_map
          ⟨atom, hretained⟩)
    · have hdiscarded := (split_atomPartition_iff split atom).mpr hretained
      rw [splitAtomEquiv_apply_of_discarded split atom hdiscarded,
        MoleculeData.disjointUnionLayers_atomLayer_inr,
        AtomLayer.val_cast]
      simpa only [AtomLayer.val_cast] using congrArg Subtype.val
        (split.realization.discardedRestriction.atomLayer_map
          ⟨atom, hdiscarded⟩)
  startLayer_map line := by
    change ((MoleculeData.disjointUnionLayers
      split.realization.retained.data
      split.realization.discarded.data
      (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
        split)).startLayer (splitLineEquiv split line)).1 =
      (split.source.2.2.1.data.layers.startLayer line).1
    by_cases hretained : line ∈
        split.source.2.2.1.data.linesInMoleculeComponents
          split.source.2.2.1.wellFormed.lineEndWellFormed
          (split.trace.targetRetainedComponents s_le_N)
    · rw [splitLineEquiv_apply_of_retained split line hretained,
        MoleculeData.disjointUnionLayers_startLayer_inl]
      simpa only [AtomLayer.val_cast] using congrArg Subtype.val
        (split.realization.retainedRestriction.startLayer_map
          ⟨line, hretained⟩)
    · have hdiscarded := (split_linePartition_iff split line).mpr hretained
      rw [splitLineEquiv_apply_of_discarded split line hdiscarded,
        MoleculeData.disjointUnionLayers_startLayer_inr,
        AtomLayer.val_cast]
      simpa only [AtomLayer.val_cast] using congrArg Subtype.val
        (split.realization.discardedRestriction.startLayer_map
          ⟨line, hdiscarded⟩)
  finishLayer_map line := by
    change FinishLayer.exactCode ((MoleculeData.disjointUnionLayers
      split.realization.retained.data
      split.realization.discarded.data
      (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
        split)).finishLayer (splitLineEquiv split line)) =
      FinishLayer.exactCode
        (split.source.2.2.1.data.layers.finishLayer line)
    by_cases hretained : line ∈
        split.source.2.2.1.data.linesInMoleculeComponents
          split.source.2.2.1.wellFormed.lineEndWellFormed
          (split.trace.targetRetainedComponents s_le_N)
    · rw [splitLineEquiv_apply_of_retained split line hretained,
        MoleculeData.disjointUnionLayers_finishLayer_inl]
      change @FinishLayer.exactCode
          split.realization.retained.data.layers.bounds
          (split.realization.retained.data.layers.finishLayer
            (split.realization.retainedRestriction.lineEquiv
              ⟨line, hretained⟩)) =
        @FinishLayer.exactCode split.source.2.2.1.data.layers.bounds
          (split.source.2.2.1.data.layers.finishLayer line)
      exact (congrArg
          (@FinishLayer.exactCode
            split.realization.retained.data.layers.bounds)
          (split.realization.retainedRestriction.finishLayer_map
            ⟨line, hretained⟩)).trans
        (FinishLayer.exactCode_cast
          split.realization.retainedRestriction.bounds_eq _)
    · have hdiscarded := (split_linePartition_iff split line).mpr hretained
      rw [splitLineEquiv_apply_of_discarded split line hdiscarded,
        MoleculeData.disjointUnionLayers_finishLayer_inr]
      change @FinishLayer.exactCode
          split.realization.retained.data.layers.bounds
          (FinishLayer.cast
            (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
              split).symm
            (split.realization.discarded.data.layers.finishLayer
              (split.realization.discardedRestriction.lineEquiv
                ⟨line, hdiscarded⟩))) =
        @FinishLayer.exactCode split.source.2.2.1.data.layers.bounds
          (split.source.2.2.1.data.layers.finishLayer line)
      exact (FinishLayer.exactCode_cast
          (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
            split).symm _).trans
        ((congrArg
          (@FinishLayer.exactCode
            split.realization.discarded.data.layers.bounds)
          (split.realization.discardedRestriction.finishLayer_map
            ⟨line, hdiscarded⟩)).trans
          (FinishLayer.exactCode_cast
            split.realization.discardedRestriction.bounds_eq _))
  linkEnds_map link := by
    have emptyLink : Fin 0 := by
      simpa [split.target_linkCount_eq_zero] using link.val
    exact Fin.elim0 emptyLink

/-- A no-link physical split target is physically isomorphic to the literal
disjoint union of its two realized complete-component restrictions. -/
def definition510Equation526PhysicalSplit_targetPhysicalIsoRawGluedCandidate
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    PhysicalLabeledMoleculeIso split.source.2.2.1
      (definition510Equation526PhysicalSplit_rawGluedCandidate
        split) where
  dataIso := splitMoleculeDataIso split
  label_map line := by
    change (LabeledMolecule.disjointUnion
      split.realization.retained split.realization.discarded
      (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
        split)
      split.realization.retainedLabelSet_disjoint_discardedLabelSet).labels
        (splitLineEquiv split line) = split.source.2.2.1.labels line
    by_cases hretained : line ∈
        split.source.2.2.1.data.linesInMoleculeComponents
          split.source.2.2.1.wellFormed.lineEndWellFormed
          (split.trace.targetRetainedComponents s_le_N)
    · rw [splitLineEquiv_apply_of_retained split line hretained,
        LabeledMolecule.disjointUnion_label_inl,
        split.realization.retainedLabel_map]
    · have hdiscarded := (split_linePartition_iff split line).mpr hretained
      rw [splitLineEquiv_apply_of_discarded split line hdiscarded,
        LabeledMolecule.disjointUnion_label_inr,
        split.realization.discardedLabel_map]

/-! ## Recombination closure -/

/-- The existing split realization data already inhabit raw restriction
recombination: no extra paper-root premise is needed for this structural step. -/
theorem definition510Equation526PhysicalRawRestrictionRecombinationCriterion_proved
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation526PhysicalRawRestrictionRecombinationCriterion
      N ell s parameters s_le_N := by
  intro first second retainedEquivalent discardedEquivalent
  rcases retainedEquivalent with ⟨retainedIso⟩
  rcases discardedEquivalent with ⟨discardedIso⟩
  change PhysicalLabeledMoleculeEquivalent first.source.2.2.1
    second.source.2.2.1
  let gluedIso : PhysicalLabeledMoleculeIso
      (definition510Equation526PhysicalSplit_rawGluedCandidate first)
      (definition510Equation526PhysicalSplit_rawGluedCandidate second) :=
    PhysicalLabeledMoleculeIso.disjointUnion
      retainedIso discardedIso
      (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
        first)
      (definition510Equation526PhysicalSplit_rawRestrictionBoundsEq
        second)
      first.realization.retainedLabelSet_disjoint_discardedLabelSet
      second.realization.retainedLabelSet_disjoint_discardedLabelSet
  exact ⟨
    (definition510Equation526PhysicalSplit_targetPhysicalIsoRawGluedCandidate
      first).trans
      (gluedIso.trans
        (definition510Equation526PhysicalSplit_targetPhysicalIsoRawGluedCandidate
          second).symm)⟩

/-- Consequently, support-relative paper-root recombination is inhabited. -/
theorem
    definition510Equation526PhysicalPaperRootRestrictionRecombinationCriterion_proved
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation526PhysicalPaperRootRestrictionRecombinationCriterion
      N ell s parameters s_le_N := by
  intro first second _ _ retainedEquivalent discardedEquivalent
  exact definition510Equation526PhysicalRawRestrictionRecombinationCriterion_proved
    first second retainedEquivalent discardedEquivalent

/-- The paper-root restricted physical forward map is injective. -/
theorem definition510Equation526PhysicalPaperRootForwardMap_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Injective
      (definition510Equation526PhysicalPaperRootForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda) :=
  (definition510Equation526PhysicalPaperRootForwardMap_injective_iff_restrictionRecombination
    two_le_Lambda).mpr
      definition510Equation526PhysicalPaperRootRestrictionRecombinationCriterion_proved


end

end Boltzmann.HardSphere
