module

public import Boltzmann.HardSphere.ExactPenroseClusters

/-!
# Explicit rerooting of a labeled molecule

The proof of Proposition 5.10 first chooses the external physical particles
`[s]` and later regards precisely those labels as the roots of the retained
molecule.  A whole-component restriction alone cannot justify that step:
restriction transports the pre-existing finish-layer data, whereas a
numerical label is not intrinsically a root.

This file supplies the missing explicit operation.  It keeps the complete
incidence structure, atom layers, line start layers, initial links, and
physical labels literally unchanged.  It replaces a line's finish value by
the root sentinel exactly when its physical label lies in a prescribed finite
set, and otherwise by the top physical layer.  The resulting molecule is
well formed.  All exact deleted-cluster carriers, component counts, bond
multigraphs, and forest predicates are therefore definitionally unchanged.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Layer data obtained by declaring exactly the prescribed physical labels
to be roots.  Non-root lines finish at the top physical layer. -/
def definition57RerootLayerData (M : LabeledMolecule)
    (rootLabels : Finset ℕ) : LayerData M.data.incidence where
  bounds := M.data.layers.bounds
  atomLayer := M.data.layers.atomLayer
  startLayer := M.data.layers.startLayer
  finishLayer := fun line =>
    if M.labels line ∈ rootLabels then
      .rootSentinel
    else
      .physical M.data.layers.bounds.top

@[simp]
theorem definition57RerootLayerData_bounds (M : LabeledMolecule)
    (rootLabels : Finset ℕ) :
    (definition57RerootLayerData M rootLabels).bounds =
      M.data.layers.bounds :=
  rfl

@[simp]
theorem definition57RerootLayerData_atomLayer (M : LabeledMolecule)
    (rootLabels : Finset ℕ) (atom : M.data.incidence.Atom) :
    (definition57RerootLayerData M rootLabels).atomLayer atom =
      M.data.layers.atomLayer atom :=
  rfl

@[simp]
theorem definition57RerootLayerData_startLayer (M : LabeledMolecule)
    (rootLabels : Finset ℕ) (line : M.data.incidence.Line) :
    (definition57RerootLayerData M rootLabels).startLayer line =
      M.data.layers.startLayer line :=
  rfl

@[simp]
theorem definition57RerootLayerData_isRootLine_iff
    (M : LabeledMolecule) (rootLabels : Finset ℕ)
    (line : M.data.incidence.Line) :
    (definition57RerootLayerData M rootLabels).IsRootLine line ↔
      M.labels line ∈ rootLabels := by
  simp [definition57RerootLayerData, LayerData.IsRootLine]

/-- Rerooting preserves the layer well-formedness constraints.  The original
start-layer inequality is retained.  Either possible new finish value
contains every physical atom layer. -/
theorem definition57RerootLayerData_wellFormed
    (M : LabeledMolecule) (rootLabels : Finset ℕ) :
    (definition57RerootLayerData M rootLabels).WellFormed := by
  constructor
  · exact M.wellFormed.layerWellFormed.parentLayersMonotone
  · intro atom line hatom
    refine ⟨(M.wellFormed.atomsWithinLifespans hatom).1, ?_⟩
    by_cases hroot : M.labels line ∈ rootLabels
    · simp [definition57RerootLayerData, hroot, FinishLayer.Contains]
    · simp only [definition57RerootLayerData, hroot, ite_false,
        FinishLayer.Contains]
      exact AtomLayer.le_upper (M.data.layers.atomLayer atom)

/-- The complete molecule data after rerooting.  Only `finishLayer` changes. -/
def definition57RerootMoleculeData (M : LabeledMolecule)
    (rootLabels : Finset ℕ) : MoleculeData where
  incidence := M.data.incidence
  layers := definition57RerootLayerData M rootLabels
  links := M.data.links

@[simp]
theorem definition57RerootMoleculeData_incidence (M : LabeledMolecule)
    (rootLabels : Finset ℕ) :
    (definition57RerootMoleculeData M rootLabels).incidence =
      M.data.incidence :=
  rfl

@[simp]
theorem definition57RerootMoleculeData_layers (M : LabeledMolecule)
    (rootLabels : Finset ℕ) :
    (definition57RerootMoleculeData M rootLabels).layers =
      definition57RerootLayerData M rootLabels :=
  rfl

@[simp]
theorem definition57RerootMoleculeData_links (M : LabeledMolecule)
    (rootLabels : Finset ℕ) :
    (definition57RerootMoleculeData M rootLabels).links = M.data.links :=
  rfl

/-- Rerooting preserves full molecule well-formedness. -/
theorem definition57RerootMoleculeData_wellFormed
    (M : LabeledMolecule) (rootLabels : Finset ℕ) :
    (definition57RerootMoleculeData M rootLabels).WellFormed := by
  refine
    { linePathWellFormed := M.wellFormed.linePathWellFormed
      atomsHaveTwoTopPorts := M.wellFormed.atomsHaveTwoTopPorts
      atomsHaveTwoBottomPorts := M.wellFormed.atomsHaveTwoBottomPorts
      parentAcyclic := M.wellFormed.parentAcyclic
      layerWellFormed := definition57RerootLayerData_wellFormed M rootLabels
      initialLinkWellFormed := ?_ }
  refine
    { linkEnds_injective :=
        M.wellFormed.initialLinkWellFormed.linkEnds_injective
      ellLo_eq_one := ?_
      endpoints_start_at_one := ?_ }
  · intro link
    exact M.wellFormed.initialLinkWellFormed.ellLo_eq_one link
  · intro link endEdge hend
    exact M.wellFormed.initialLinkWellFormed.endpoints_start_at_one
      link endEdge hend

/-- A labeled molecule with the prescribed physical root-label set. -/
def definition57RerootLabeledMolecule (M : LabeledMolecule)
    (rootLabels : Finset ℕ) : LabeledMolecule where
  data := definition57RerootMoleculeData M rootLabels
  wellFormed := definition57RerootMoleculeData_wellFormed M rootLabels
  labels := M.labels

@[simp]
theorem definition57RerootLabeledMolecule_data (M : LabeledMolecule)
    (rootLabels : Finset ℕ) :
    (definition57RerootLabeledMolecule M rootLabels).data =
      definition57RerootMoleculeData M rootLabels :=
  rfl

@[simp]
theorem definition57RerootLabeledMolecule_labels_apply
    (M : LabeledMolecule) (rootLabels : Finset ℕ)
    (line : M.data.incidence.Line) :
    (definition57RerootLabeledMolecule M rootLabels).labels line =
      M.labels line :=
  rfl

@[simp]
theorem definition57RerootLabeledMolecule_labelSet
    (M : LabeledMolecule) (rootLabels : Finset ℕ) :
    (definition57RerootLabeledMolecule M rootLabels).labels.labelSet =
      M.labels.labelSet :=
  rfl

@[simp]
theorem definition57RerootLabeledMolecule_isRootLine_iff
    (M : LabeledMolecule) (rootLabels : Finset ℕ)
    (line : M.data.incidence.Line) :
    (definition57RerootLabeledMolecule M rootLabels).data.layers.IsRootLine
        line ↔
      M.labels line ∈ rootLabels :=
  definition57RerootLayerData_isRootLine_iff M rootLabels line

/-- The new intrinsic root-label set is the prescribed set restricted to
labels actually occurring in the molecule. -/
theorem definition57RerootLabeledMolecule_rootLabelSet
    (M : LabeledMolecule) (rootLabels : Finset ℕ) :
    (definition57RerootLabeledMolecule M rootLabels).labels.rootLabelSet
        (definition57RerootLabeledMolecule M rootLabels).data.layers =
      rootLabels ∩ M.labels.labelSet := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hline⟩ :=
      ((definition57RerootLabeledMolecule M rootLabels).labels
        |>.mem_rootLabelSet
          (definition57RerootLabeledMolecule M rootLabels).data.layers
          label).mp hlabel
    rw [definition57RerootLabeledMolecule_isRootLine_iff] at hroot
    rw [Finset.mem_inter]
    have hMline : M.labels line = label := hline
    rw [hMline] at hroot
    exact ⟨hroot, (M.labels.mem_labelSet label).mpr ⟨line, hMline⟩⟩
  · intro hlabel
    rw [Finset.mem_inter] at hlabel
    obtain ⟨line, hline⟩ := (M.labels.mem_labelSet label).mp hlabel.2
    apply ((definition57RerootLabeledMolecule M rootLabels).labels
      |>.mem_rootLabelSet
        (definition57RerootLabeledMolecule M rootLabels).data.layers
        label).mpr
    refine ⟨line, ?_, hline⟩
    rw [definition57RerootLabeledMolecule_isRootLine_iff]
    rw [hline]
    exact hlabel.1

/-- If every prescribed root label occurs, rerooting realizes that finite set
exactly as the intrinsic root-label set. -/
theorem definition57RerootLabeledMolecule_rootLabelSet_eq
    (M : LabeledMolecule) (rootLabels : Finset ℕ)
    (hsubset : rootLabels ⊆ M.labels.labelSet) :
    (definition57RerootLabeledMolecule M rootLabels).labels.rootLabelSet
        (definition57RerootLabeledMolecule M rootLabels).data.layers =
      rootLabels := by
  rw [definition57RerootLabeledMolecule_rootLabelSet,
    Finset.inter_eq_left.mpr hsubset]

/-- Rerooting by `[1,s]` gives the exact Definition-5.7 root-label equation
whenever all of those physical labels occur. -/
theorem definition57RerootLabeledMolecule_rootLabelsAreInitialSegment
    (M : LabeledMolecule) (s : ℕ)
    (hsubset : Finset.Icc 1 s ⊆ M.labels.labelSet) :
    Definition57RootLabelsAreInitialSegment s
      (definition57RerootLabeledMolecule M (Finset.Icc 1 s)) :=
  definition57RerootLabeledMolecule_rootLabelSet_eq M
    (Finset.Icc 1 s) hsubset

/-- The fixed physical layer interval is unchanged by rerooting. -/
theorem definition57RerootLabeledMolecule_isSingleLayerAt_iff
    (M : LabeledMolecule) (rootLabels : Finset ℕ) (ell : ℕ) :
    Definition57IsSingleLayerAt ell
        (definition57RerootLabeledMolecule M rootLabels) ↔
      Definition57IsSingleLayerAt ell M :=
  Iff.rfl

/-- Every exact cluster particle count is definitionally unchanged. -/
theorem definition57RerootLabeledMolecule_exactClusterParticleNumber_eq
    (M : LabeledMolecule) (rootLabels : Finset ℕ)
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterParticleNumber
        (definition57RerootLabeledMolecule M rootLabels) cluster =
      definition57ExactClusterParticleNumber M cluster :=
  rfl

/-- Every exact cluster recollision number is definitionally unchanged. -/
theorem definition57RerootLabeledMolecule_exactClusterRecollisionNumber_eq
    (M : LabeledMolecule) (rootLabels : Finset ℕ)
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterRecollisionNumber
        (definition57RerootLabeledMolecule M rootLabels) cluster =
      definition57ExactClusterRecollisionNumber M cluster :=
  rfl

/-- Every exact component cluster count is definitionally unchanged. -/
theorem definition57RerootLabeledMolecule_exactComponentClusterNumber_eq
    (M : LabeledMolecule) (rootLabels : Finset ℕ)
    (component : Definition57ExactComponent M) :
    definition57ExactComponentClusterNumber
        (definition57RerootLabeledMolecule M rootLabels) component =
      definition57ExactComponentClusterNumber M component :=
  rfl

/-- The exact auxiliary cluster-graph forest condition is unchanged. -/
theorem definition57RerootLabeledMolecule_exactClusterGraphIsForest_iff
    (M : LabeledMolecule) (rootLabels : Finset ℕ) :
    Definition57ExactClusterGraphIsForest
        (definition57RerootLabeledMolecule M rootLabels) ↔
      Definition57ExactClusterGraphIsForest M :=
  Iff.rfl

/-- A component of the rerooted molecule contains an intrinsic root exactly
when it contains a line whose unchanged physical label is prescribed. -/
theorem definition57RerootLabeledMolecule_componentContainsRoot_iff
    (M : LabeledMolecule) (rootLabels : Finset ℕ)
    (component : Definition57ExactComponent M) :
    Definition57ExactComponentContainsRoot
        (definition57RerootLabeledMolecule M rootLabels) component ↔
      ∃ line : M.data.incidence.Line,
        M.labels line ∈ rootLabels ∧
          definition57ExactComponentOfLine M line = component := by
  simp only [Definition57ExactComponentContainsRoot,
    definition57RerootLabeledMolecule_isRootLine_iff]
  rfl

end

end Boltzmann.HardSphere
