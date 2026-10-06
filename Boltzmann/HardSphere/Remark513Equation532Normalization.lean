module

public import Boltzmann.HardSphere.PenroseOperatorBridge
public import Boltzmann.Molecule.Remark513Normalization

/-!
# Remark 5.13 normalization and carrier-exact equation (5.15)

Remark 5.13 restricts the complete physical-label set of a one-layer molecule
to `[1, |M|_p]`.  Definition 5.7(2c) justifies that restriction only when the
relabeling preserves the order of labels inside every component.  This file
connects the canonical increasing normalization to the carrier-exact
equation-(5.15) interface.

The paper uses positive physical labels.  The current general
`LabeledMolecule` type permits the natural-number label `0`, so positivity is
kept as an explicit premise.  Without it, a non-root line labeled `0` can
change order relative to a root line when it is normalized above `[1, s]`.

The final operator equality remains conditional on
`Definition57Equation515CarrierExact`.  No Penrose operator is constructed
here, and no non-root integral from equation (5.32), arbitrary-representative
covariance, Definition-5.11 quotient descent, or equation (5.34) is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Positive physical labels -/

/-- The paper-facing positivity condition on every physical particle label.

It is separate from `LineLabeling`, whose natural-number codomain also
contains `0`. -/
def Definition57PhysicalLabelsPositive (M : LabeledMolecule) : Prop :=
  ∀ line, 1 ≤ M.labels line

/-- An ambient one-based label bound supplies the positivity condition used
by the normalization bridge. -/
theorem definition57PhysicalLabelsPositive_of_labelSet_subset_Icc
    (M : LabeledMolecule) (N : ℕ)
    (labelsSubset : M.labels.labelSet ⊆ Finset.Icc 1 N) :
    Definition57PhysicalLabelsPositive M := by
  intro line
  have lineMem : M.labels line ∈ M.labels.labelSet :=
    (M.labels.mem_labelSet (M.labels line)).mpr ⟨line, rfl⟩
  exact (Finset.mem_Icc.mp (labelsSubset lineMem)).1

/-- If the root labels are `[1, s]` and all labels are positive, every
non-root label is strictly greater than `s`. -/
theorem Definition57PhysicalLabelsPositive.nonroot_label_gt_rootIndex
    {M : LabeledMolecule} {s : ℕ}
    (positive : Definition57PhysicalLabelsPositive M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (line : M.data.incidence.Line)
    (nonroot : ¬ M.data.layers.IsRootLine line) :
    s < M.labels line := by
  by_contra notGreater
  have labelMemInterval : M.labels line ∈ Finset.Icc 1 s :=
    Finset.mem_Icc.mpr ⟨positive line, Nat.le_of_not_gt notGreater⟩
  have labelMemRoots :
      M.labels line ∈ M.labels.rootLabelSet M.data.layers := by
    rw [rootLabels]
    exact labelMemInterval
  obtain ⟨rootLine, rootLineIsRoot, sameLabel⟩ :=
    (M.labels.mem_rootLabelSet M.data.layers (M.labels line)).mp
      labelMemRoots
  have sameLine : rootLine = line := M.labels.injective sameLabel
  exact nonroot (sameLine ▸ rootLineIsRoot)

/-! ## The canonical normalization as an order-preserving relabeling -/

/-- Install the canonical Remark-5.13 normalization on a one-layer molecule.
The complete molecule data and all layer witnesses remain unchanged. -/
def remark513NormalizedOneLayerMolecule
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s) :
    Definition57OneLayerMolecule ell where
  molecule := remark513NormalizedRepresentative M.molecule s rootLabels
  layer_positive := M.layer_positive
  lowestLayer_eq := M.lowestLayer_eq
  highestLayer_eq := M.highestLayer_eq

@[simp]
theorem remark513NormalizedOneLayerMolecule_molecule
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s) :
    (remark513NormalizedOneLayerMolecule M s rootLabels).molecule =
      remark513NormalizedRepresentative M.molecule s rootLabels :=
  rfl

/-- The canonical increasing normalization satisfies Footnote 8's
within-component order condition when the source physical labels are
positive.  Its order preservation is actually global on non-root lines; the
component premise is used only to match the exact equation-(5.15) interface.
-/
def definition57Remark513NormalizationRelabeling
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule) :
    Definition57OrderPreservingNonrootRelabeling M.molecule
      (remark513NormalizedOneLayerMolecule M s rootLabels).molecule where
  dataIso := MoleculeDataIso.refl M.molecule.data
  rootLabel_map line root := by
    exact remark513NormalizedLabeling_apply_root
      M.molecule s rootLabels line root
  order_within_component first second _ sameOrder := by
    change remark513NormalizedLabeling M.molecule s rootLabels second <
      remark513NormalizedLabeling M.molecule s rootLabels first
    by_cases firstRoot : M.molecule.data.layers.IsRootLine first
    · by_cases secondRoot : M.molecule.data.layers.IsRootLine second
      · rw [remark513NormalizedLabeling_apply_root
            M.molecule s rootLabels second secondRoot,
          remark513NormalizedLabeling_apply_root
            M.molecule s rootLabels first firstRoot]
        exact sameOrder
      · have firstLabelMem :
            M.molecule.labels first ∈ Finset.Icc 1 s := by
          rw [← rootLabels]
          exact (M.molecule.labels.mem_rootLabelSet
            M.molecule.data.layers (M.molecule.labels first)).mpr
              ⟨first, firstRoot, rfl⟩
        have secondLabelGreater :=
          positive.nonroot_label_gt_rootIndex rootLabels second secondRoot
        have firstLabelUpper := (Finset.mem_Icc.mp firstLabelMem).2
        omega
    · by_cases secondRoot : M.molecule.data.layers.IsRootLine second
      · rw [remark513NormalizedLabeling_apply_root
            M.molecule s rootLabels second secondRoot,
          remark513NormalizedLabeling_apply_nonroot
            M.molecule s rootLabels first firstRoot]
        have secondLabelMem :
            M.molecule.labels second ∈ Finset.Icc 1 s := by
          rw [← rootLabels]
          exact (M.molecule.labels.mem_rootLabelSet
            M.molecule.data.layers (M.molecule.labels second)).mpr
              ⟨second, secondRoot, rfl⟩
        have firstNormalizedMem :=
          (remark513NonrootLineNormalizationEquiv
            M.molecule s rootLabels ⟨first, firstRoot⟩).2
        have secondLabelUpper := (Finset.mem_Icc.mp secondLabelMem).2
        have firstLabelLower := (Finset.mem_Icc.mp firstNormalizedMem).1
        omega
      · rw [remark513NormalizedLabeling_apply_nonroot
            M.molecule s rootLabels second secondRoot,
          remark513NormalizedLabeling_apply_nonroot
            M.molecule s rootLabels first firstRoot]
        exact
          (remark513NonrootLineNormalizationEquiv_lt_iff
            M.molecule s rootLabels
              ⟨second, secondRoot⟩ ⟨first, firstRoot⟩).2 sameOrder

@[simp]
theorem definition57Remark513NormalizationRelabeling_dataIso
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule) :
    (definition57Remark513NormalizationRelabeling
      M s rootLabels positive).dataIso =
        MoleculeDataIso.refl M.molecule.data :=
  rfl

/-! ## Identity phase-coordinate renaming -/

/-- The carrier-exact configuration equivalence induced by the identity
`MoleculeDataIso` is pointwise the identity. -/
@[simp]
theorem definition57MoleculeDataIsoConfigurationEquiv_refl_apply
    {d : ℕ} (data : MoleculeData)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    definition57MoleculeDataIsoConfigurationEquiv
        (MoleculeDataIso.refl data) z = z := by
  funext index
  rw [definition57MoleculeDataIsoConfigurationEquiv_apply]
  rfl

/-- Renaming phase variables along the identity molecule-data isomorphism
leaves every real-valued input function unchanged. -/
@[simp]
theorem definition57RenameFunctionByMoleculeDataIso_refl
    {d : ℕ} (data : MoleculeData)
    (f : Definition57Function
      (Boltzmann.Configuration d data.incidence.lineCount)) :
    definition57RenameFunctionByMoleculeDataIso
        (MoleculeDataIso.refl data) f = f := by
  funext z
  rw [definition57RenameFunctionByMoleculeDataIso_apply,
    definition57MoleculeDataIsoConfigurationEquiv_refl_apply]

/-- The concrete data isomorphism carried by canonical Remark-5.13
normalization acts trivially on phase configurations. -/
@[simp]
theorem definition57Remark513Normalization_configurationEquiv_apply
    {d ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule)
    (z : Boltzmann.Configuration d
      (remark513NormalizedOneLayerMolecule M s rootLabels).molecule.data.incidence.lineCount) :
    definition57MoleculeDataIsoConfigurationEquiv
        (definition57Remark513NormalizationRelabeling
          M s rootLabels positive).dataIso z = z := by
  funext index
  rw [definition57MoleculeDataIsoConfigurationEquiv_apply]
  rfl

/-- Canonical Remark-5.13 normalization leaves a function unchanged after
the exact phase-coordinate rename from equation (5.15). -/
@[simp]
theorem definition57Remark513Normalization_renameFunction
    {d ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule)
    (f : Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)) :
    definition57RenameFunctionByMoleculeDataIso
        (definition57Remark513NormalizationRelabeling
          M s rootLabels positive).dataIso f = f := by
  funext z
  rw [definition57RenameFunctionByMoleculeDataIso_apply,
    definition57Remark513Normalization_configurationEquiv_apply]

/-! ## Conditional pointwise consequence of equation (5.15) -/

/-- Carrier-exact equation (5.15) identifies the Penrose operators before and
after canonical Remark-5.13 normalization, pointwise on their common literal
phase carrier.

This theorem uses the supplied equation-(5.15) property; it neither constructs
the Penrose family nor asserts covariance under arbitrary Definition-3.3
representative changes. -/
theorem definition57Equation515CarrierExact_remark513Normalized_apply
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule)
    (f : Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    penrose (remark513NormalizedOneLayerMolecule M s rootLabels) f z =
      penrose M f z := by
  have pointwise := definition57Equation515CarrierExact_apply
    equation515 M (remark513NormalizedOneLayerMolecule M s rootLabels)
      (definition57Remark513NormalizationRelabeling
        M s rootLabels positive) f z
  simpa only [definition57Remark513Normalization_renameFunction,
    definition57Remark513Normalization_configurationEquiv_apply]
    using pointwise

end

end Boltzmann.HardSphere
