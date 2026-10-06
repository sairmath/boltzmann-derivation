module

public import Boltzmann.HardSphere.Section5RegularCUnionRoots
public import Boltzmann.HardSphere.Section5ActualSplitReadback

/-!
# Actual selected realization of any regular retained/complement union

The retained input is an arbitrary paper-domain exact F molecule. The
complement is any bounded full C-molecule with the literal missing labels.
All conditions needed by the original selected construction follow from
these input clauses and the already proved disjoint-union theorems.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

/-- Literal disjoint union preserves free and empty ends. -/
theorem labeledDisjointUnion_isFull (left right : LabeledMolecule)
    (bounds : left.data.layers.bounds = right.data.layers.bounds)
    (disjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (leftFull : left.data.IsFull) (rightFull : right.data.IsFull) :
    (LabeledMolecule.disjointUnion left right bounds disjoint).data.IsFull := by
  apply (RawIncidence.disjointUnion left.data.incidence right.data.incidence).isFull_iff_no_fixedEnd.mpr
  apply RawIncidence.disjointUnion_edge_cases left.data.incidence right.data.incidence
  · intro edge
    rw [RawIncidence.disjointUnion_edgeForm_inl]
    exact left.data.incidence.isFull_iff_no_fixedEnd.mp leftFull edge
  · intro edge
    rw [RawIncidence.disjointUnion_edgeForm_inr]
    exact right.data.incidence.isFull_iff_no_fixedEnd.mp rightFull edge

/-- Each component of an arbitrary regular F molecule has an original
external physical label, without any creation-image premise. -/
theorem regular_component_has_externalLabel
    {ell s : ℕ} {parameters : Definition57Parameters} {M : LabeledMolecule}
    (regular : Definition57ExactIsFRepresentative parameters ell s M)
    (component : Definition57ExactComponent M) :
    ∃ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M line = component ∧ M.labels line ∈ Finset.Icc 1 s := by
  rcases regular.1 with ⟨_, _, roots, contains, _, _⟩
  obtain ⟨line, root, owner⟩ := contains component
  refine ⟨line, owner, ?_⟩
  rw [← roots]
  exact (M.labels.mem_rootLabelSet M.data.layers _).mpr ⟨line, root, rfl⟩

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  (left right : Definition57OneLayerMolecule ell)
  (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \ left.molecule.labels.labelSet)

include rightLabels in
/-- The printed complement has labels disjoint from the retained molecule. -/
theorem regularComplement_labels_disjoint :
    Disjoint left.molecule.labels.labelSet right.molecule.labels.labelSet := by
  rw [rightLabels]
  exact Finset.disjoint_left.mpr (fun _ kept dropped => (Finset.mem_sdiff.mp dropped).2 kept)

/-- The literal union of arbitrary retained and complementary paper molecules. -/
abbrev regularComplementUnion : Definition57OneLayerMolecule ell :=
  definition57OneLayerDisjointUnion left right (regularComplement_labels_disjoint left right rightLabels)

/-- This arbitrary regular/complement pair produces an ORIGINAL selected
physical split. No prior actual pair, retained-image or creation witness
is an input. -/
theorem exists_regularComplement_source_split
    (s_le_N : s ≤ N) (two : 2 ≤ parameters.Lambda)
    (regular : Definition57ExactIsFRepresentative parameters ell s left.molecule)
    (leftFull : left.molecule.data.IsFull)
    (leftNoLinks : left.molecule.data.incidence.linkCount = 0)
    (leftLabels : left.molecule.labels.labelSet ⊆ Finset.Icc 1 N)
    (rightC : right.molecule.data.IsCMolecule)
    (rightFull : right.molecule.data.IsFull)
    (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
    (rightBounds : Definition57ExactEveryClusterWithinBounds parameters right.molecule) :
    ∃ split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N,
      Nonempty (PhysicalLabeledMoleculeIso (regularComplementUnion left right rightLabels).molecule
        split.source.2.2.1) ∧
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
        ).AllRootComponentsSmall parameters.Lambda split.source.2.1.1 := by
  let union := regularComplementUnion left right rightLabels
  let bounds := definition57OneLayerDisjointUnion_bounds_eq left right
  let disjoint := regularComplement_labels_disjoint left right rightLabels
  have full : union.molecule.data.IsFull :=
    labeledDisjointUnion_isFull left.molecule right.molecule bounds disjoint leftFull rightFull
  have noLinks : union.molecule.data.incidence.linkCount = 0 := by
    change left.molecule.data.incidence.linkCount + right.molecule.data.incidence.linkCount = 0
    rw [leftNoLinks, rightNoLinks]
  have labelsFull : union.molecule.labels.labelSet = Finset.Icc 1 N := by
    rw [LabeledMolecule.disjointUnion_labelSet, rightLabels]
    exact Finset.union_sdiff_of_subset leftLabels
  have forest : Definition57ExactClusterGraphIsForest union.molecule :=
    definition57ExactClusterGraphIsForest_disjointUnion left.molecule right.molecule bounds disjoint
      regular.1.2.2.2.2.2 (cMolecule_exactClusterGraphIsForest right.molecule rightC)
  have clusterBounds : Definition57ExactEveryClusterWithinBounds parameters union.molecule :=
    definition57ExactEveryClusterWithinBounds_disjointUnion parameters left.molecule right.molecule
      bounds disjoint regular.1.2.2.2.2.1 rightBounds
  have rooted : Definition57OComponentsContainExternalRoot s union.molecule :=
    disjointUnion_oComponentsContainExternalRoot left.molecule right.molecule bounds disjoint rightC
      (regular_component_has_externalLabel regular)
  have small : ∀ component, definition57ExactComponentClusterNumber union.molecule component < parameters.Lambda :=
    definition514LabeledDisjointUnion_exactComponentClusterNumber_lt left.molecule right.molecule
      bounds disjoint parameters.Lambda regular.2 (fun component => by
        rw [definition57ExactComponentClusterNumber_eq_one_of_isCMolecule right.molecule rightC component]
        omega)
  obtain ⟨base, target, iso, F, schedule, ⟨trace⟩, selectedSmall⟩ :=
    exists_fullRegular_selected_trace s_le_N union full noLinks labelsFull forest clusterBounds rooted small
  let source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N :=
    ⟨base, F, target, schedule, ⟨trace⟩⟩
  let split := definition510Equation526PhysicalCanonicalSplitBoundary source two schedule trace
  exact ⟨split, ⟨iso⟩, selectedSmall⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
