module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedFlow
public import Boltzmann.Molecule.AssociatedIntegral

/-!
# Exact retained-coordinate charts after the complement-flow integral

For a fixed raw strict physical retained representative `M`, the complement
flow in equation (5.38) leaves a configuration on the complement of
`[N] \ p(M)`.  Those remaining coordinates are therefore exactly the
physical labels in `p(M)`.  This file constructs the canonical coordinate
equivalence from that carrier to the particle lines of `M`, and then splits
the line configuration into its root and non-root blocks.

The first step is the literal double-complement equivalence inside `[N]`.
The second step uses the injective physical labeling of `M`, rather than an
arbitrary finite-cardinality bijection.  Both reindexing and the final
root/non-root split are measurable equivalences preserving the exact finite
product phase volume.

The target carrier depends on the raw representative's molecule data.  No
quotient representative is selected here and no quotient-level descent of
this dependent chart is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Double-complement labels -/

/-- A label outside the complement of `lambda` is canonically a label in
`lambda`.  Both maps preserve the literal ambient one-based label. -/
def definition538ComplementOfComplementLabelEquiv
    {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Definition51ComplementLabel (Finset.univ \ lambda) ≃
      Definition51SubsetLabel lambda where
  toFun label := ⟨label.1, by
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using
      label.2⟩
  invFun label := ⟨label.1, by
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using
      label.2⟩
  left_inv label := by
    exact Subtype.ext rfl
  right_inv label := by
    exact Subtype.ext rfl

@[simp]
theorem definition538ComplementOfComplementLabelEquiv_value
    {N : ℕ} (lambda : Definition51ParticleSubset N)
    (label : Definition51ComplementLabel (Finset.univ \ lambda)) :
    (definition538ComplementOfComplementLabelEquiv lambda label).1 = label.1 :=
  rfl

@[simp]
theorem definition538ComplementOfComplementLabelEquiv_symm_value
    {N : ℕ} (lambda : Definition51ParticleSubset N)
    (label : Definition51SubsetLabel lambda) :
    ((definition538ComplementOfComplementLabelEquiv lambda).symm label).1 =
      label.1 :=
  rfl

/-! ## Exact physical labels and molecule lines -/

/-- The coordinates outside the strict complement `[N] \ p(M)` are
canonically the particle lines of the fixed retained representative `M`.
The equivalence is the double-complement map followed by the inverse of the
physical line-label equivalence. -/
def definition538PhysicalRetainedComplementLabelLineEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Definition51ComplementLabel
        (definition538PhysicalRetainedComplementParticleSubset
          (definition510Equation517PhysicalRetainedClass retained)) ≃
      retained.1.data.incidence.Line := by
  simpa only [definition538PhysicalRetainedComplementParticleSubset_mk,
    definition510Equation517ComplementParticleSubset] using
    (definition538ComplementOfComplementLabelEquiv
      (definition510Equation517LabeledMoleculeParticleSubset
        N retained.1)).trans
      (definition510Equation517LabeledMoleculeLineLabelEquiv
        retained.1 retained.2.2).symm

/-- The inverse line coordinate has exactly the original physical label of
that line. -/
@[simp]
theorem definition538PhysicalRetainedComplementLabelLineEquiv_symm_value
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (line : retained.1.data.incidence.Line) :
    ((definition538PhysicalRetainedComplementLabelLineEquiv retained).symm
      line).1.1 = retained.1.labels line := by
  rfl

/-- Applying the line chart to a retained physical label recovers that
literal label through the molecule's labeling. -/
@[simp]
theorem definition538PhysicalRetainedComplementLabelLineEquiv_apply_value
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained))) :
    retained.1.labels
        (definition538PhysicalRetainedComplementLabelLineEquiv retained
          label) =
      label.1.1 := by
  let e := definition538PhysicalRetainedComplementLabelLineEquiv retained
  calc
    retained.1.labels (e label) = ((e.symm (e label)).1.1) :=
      (definition538PhysicalRetainedComplementLabelLineEquiv_symm_value
        retained (e label)).symm
    _ = label.1.1 := congrArg (fun item ↦ item.1.1) (e.symm_apply_apply label)

/-! ## Measurable line and root/non-root charts -/

/-- Reindex the retained physical coordinates by the exact particle lines
of the fixed representative. -/
def definition538PhysicalRetainedLineConfigurationMeasurableEquiv
    (d : ℕ) {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset
          (definition510Equation517PhysicalRetainedClass retained)) ≃ᵐ
      (retained.1.data.incidence.Line → Boltzmann.PhasePoint d) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : retained.1.data.incidence.Line ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalRetainedComplementLabelLineEquiv retained)

/-- Evaluation of the line chart at the line corresponding to a physical
retained label is literal coordinate evaluation. -/
@[simp]
theorem definition538PhysicalRetainedLineConfigurationMeasurableEquiv_apply
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)))
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained))) :
    definition538PhysicalRetainedLineConfigurationMeasurableEquiv
        d retained configuration
        (definition538PhysicalRetainedComplementLabelLineEquiv retained
          label) =
      configuration label := by
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : retained.1.data.incidence.Line ↦
      Boltzmann.PhasePoint d)
    (definition538PhysicalRetainedComplementLabelLineEquiv retained)
    configuration label

/-- Split a molecule-line configuration into the exact root and non-root
line carriers. -/
def definition538MoleculeLineConfigurationSplitMeasurableEquiv
    (d : ℕ) (M : LabeledMolecule) :
    (M.data.incidence.Line → Boltzmann.PhasePoint d) ≃ᵐ
      MoleculeRootConfiguration d M.data ×
        MoleculeNonrootConfiguration d M.data :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : M.data.incidence.Line ↦ Boltzmann.PhasePoint d)
    M.data.layers.IsRootLine

@[simp]
theorem definition538MoleculeLineConfigurationSplitMeasurableEquiv_root_apply
    {d : ℕ} (M : LabeledMolecule)
    (configuration : M.data.incidence.Line → Boltzmann.PhasePoint d)
    (root : RootLine M.data.layers) :
    (definition538MoleculeLineConfigurationSplitMeasurableEquiv
      d M configuration).1 root = configuration root.1 :=
  rfl

@[simp]
theorem
    definition538MoleculeLineConfigurationSplitMeasurableEquiv_nonroot_apply
    {d : ℕ} (M : LabeledMolecule)
    (configuration : M.data.incidence.Line → Boltzmann.PhasePoint d)
    (nonroot : NonrootLine M.data.layers) :
    (definition538MoleculeLineConfigurationSplitMeasurableEquiv
      d M configuration).2 nonroot = configuration nonroot.1 :=
  rfl

/-- The complete exact retained-coordinate chart: physical coordinates on
`p(M)`, presented as the complement of `[N] \ p(M)`, become the molecule's
root and non-root line configurations. -/
def definition538PhysicalRetainedRootNonrootMeasurableEquiv
    (d : ℕ) {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset
          (definition510Equation517PhysicalRetainedClass retained)) ≃ᵐ
      MoleculeRootConfiguration d retained.1.data ×
        MoleculeNonrootConfiguration d retained.1.data :=
  (definition538PhysicalRetainedLineConfigurationMeasurableEquiv
    d retained).trans
      (definition538MoleculeLineConfigurationSplitMeasurableEquiv
        d retained.1)

/-- The root component reads the coordinate carrying the root line's exact
physical label. -/
@[simp]
theorem definition538PhysicalRetainedRootNonrootMeasurableEquiv_root_apply
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)))
    (root : RootLine retained.1.data.layers) :
    (definition538PhysicalRetainedRootNonrootMeasurableEquiv
      d retained configuration).1 root =
      configuration
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm root.1) := by
  change
    definition538PhysicalRetainedLineConfigurationMeasurableEquiv
        d retained configuration root.1 = _
  have evaluated :=
    definition538PhysicalRetainedLineConfigurationMeasurableEquiv_apply
      retained configuration
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm root.1)
  simpa using evaluated

/-- The non-root component reads the coordinate carrying the non-root
line's exact physical label. -/
@[simp]
theorem
    definition538PhysicalRetainedRootNonrootMeasurableEquiv_nonroot_apply
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)))
    (nonroot : NonrootLine retained.1.data.layers) :
    (definition538PhysicalRetainedRootNonrootMeasurableEquiv
      d retained configuration).2 nonroot =
      configuration
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm nonroot.1) := by
  change
    definition538PhysicalRetainedLineConfigurationMeasurableEquiv
        d retained configuration nonroot.1 = _
  have evaluated :=
    definition538PhysicalRetainedLineConfigurationMeasurableEquiv_apply
      retained configuration
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm nonroot.1)
  simpa using evaluated

/-! ## Exact assembly formulas -/

/-- Assemble root and non-root molecule coordinates back into the retained
physical coordinate carrier. -/
def definition538PhysicalRetainedAssembleRootNonrootConfiguration
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (parts : MoleculeRootConfiguration d retained.1.data ×
      MoleculeNonrootConfiguration d retained.1.data) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)) :=
  (definition538PhysicalRetainedRootNonrootMeasurableEquiv
    d retained).symm parts

@[simp]
theorem definition538PhysicalRetainedAssembleRootNonrootConfiguration_root
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (parts : MoleculeRootConfiguration d retained.1.data ×
      MoleculeNonrootConfiguration d retained.1.data)
    (root : RootLine retained.1.data.layers) :
    definition538PhysicalRetainedAssembleRootNonrootConfiguration
        retained parts
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm root.1) =
      parts.1 root := by
  let chart := definition538PhysicalRetainedRootNonrootMeasurableEquiv
    d retained
  let configuration := chart.symm parts
  calc
    definition538PhysicalRetainedAssembleRootNonrootConfiguration
        retained parts
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm root.1) =
      (chart configuration).1 root := by
        symm
        exact definition538PhysicalRetainedRootNonrootMeasurableEquiv_root_apply
          retained configuration root
    _ = parts.1 root := by
      exact congrArg (fun value ↦ value.1 root)
        (chart.apply_symm_apply parts)

@[simp]
theorem
    definition538PhysicalRetainedAssembleRootNonrootConfiguration_nonroot
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (parts : MoleculeRootConfiguration d retained.1.data ×
      MoleculeNonrootConfiguration d retained.1.data)
    (nonroot : NonrootLine retained.1.data.layers) :
    definition538PhysicalRetainedAssembleRootNonrootConfiguration
        retained parts
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm nonroot.1) =
      parts.2 nonroot := by
  let chart := definition538PhysicalRetainedRootNonrootMeasurableEquiv
    d retained
  let configuration := chart.symm parts
  calc
    definition538PhysicalRetainedAssembleRootNonrootConfiguration
        retained parts
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm nonroot.1) =
      (chart configuration).2 nonroot := by
        symm
        exact
          definition538PhysicalRetainedRootNonrootMeasurableEquiv_nonroot_apply
            retained configuration nonroot
    _ = parts.2 nonroot := by
      exact congrArg (fun value ↦ value.2 nonroot)
        (chart.apply_symm_apply parts)

/-! ## Product-volume preservation -/

/-- Exact physical-label reindexing preserves the finite product phase
volume. -/
theorem
    measurePreserving_definition538PhysicalRetainedLineConfigurationMeasurableEquiv
    (d : ℕ) {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    MeasurePreserving
      (definition538PhysicalRetainedLineConfigurationMeasurableEquiv
        d retained) :=
  MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : retained.1.data.incidence.Line ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalRetainedComplementLabelLineEquiv retained)

/-- The literal root/non-root split preserves the product of the two exact
subconfiguration volumes. -/
theorem
    measurePreserving_definition538MoleculeLineConfigurationSplitMeasurableEquiv
    (d : ℕ) (M : LabeledMolecule) :
    MeasurePreserving
      (definition538MoleculeLineConfigurationSplitMeasurableEquiv d M :
        (M.data.incidence.Line → Boltzmann.PhasePoint d) →
          MoleculeRootConfiguration d M.data ×
            MoleculeNonrootConfiguration d M.data)
      (Measure.pi fun _ : M.data.incidence.Line ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
      ((Measure.pi fun _ : RootLine M.data.layers ↦
          (volume : Measure (Boltzmann.PhasePoint d))).prod
        (Measure.pi fun _ : NonrootLine M.data.layers ↦
          (volume : Measure (Boltzmann.PhasePoint d)))) := by
  exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : M.data.incidence.Line ↦
      (volume : Measure (Boltzmann.PhasePoint d)))
    M.data.layers.IsRootLine

/-- The complete retained chart preserves exactly
`volume_root.prod volume_nonroot`. -/
theorem
    measurePreserving_definition538PhysicalRetainedRootNonrootMeasurableEquiv
    (d : ℕ) {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    MeasurePreserving
      (definition538PhysicalRetainedRootNonrootMeasurableEquiv d retained :
        Definition51ComplementConfiguration d
            (definition538PhysicalRetainedComplementParticleSubset
              (definition510Equation517PhysicalRetainedClass retained)) →
          MoleculeRootConfiguration d retained.1.data ×
            MoleculeNonrootConfiguration d retained.1.data)
      (Measure.pi fun _ : Definition51ComplementLabel
          (definition538PhysicalRetainedComplementParticleSubset
            (definition510Equation517PhysicalRetainedClass retained)) ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
      ((Measure.pi fun _ : RootLine retained.1.data.layers ↦
          (volume : Measure (Boltzmann.PhasePoint d))).prod
        (Measure.pi fun _ : NonrootLine retained.1.data.layers ↦
          (volume : Measure (Boltzmann.PhasePoint d)))) := by
  exact
    (measurePreserving_definition538MoleculeLineConfigurationSplitMeasurableEquiv
      d retained.1).comp
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : retained.1.data.incidence.Line ↦
          (volume : Measure (Boltzmann.PhasePoint d)))
        (definition538PhysicalRetainedComplementLabelLineEquiv retained))

end

end Boltzmann.HardSphere
