module

public import Boltzmann.HardSphere.Proposition512Equation538ConfigurationHeadTailFubini
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates

/-!
# Fixed-root physical non-root Fubini for equation (5.38)

For a representative normalized as in Remark 5.13, the physical chart sends
the root labels `[1,s]` to the first `s` finite coordinates and sends every
non-root line to its literal zero-based coordinate after that root block.
This file restricts that physical chart to an explicit equivalence

`NonrootLine M ≃ Fin (|M|ₚ - s)`

and lifts it to a measure-preserving equivalence of phase configurations.
The construction reads the physical normalized coordinate of each line; it
does not select an equivalence from an equality of finite cardinalities.

The pointwise chart square identifies molecule assembly with the standard
fixed root/head block configuration.  Combining that square with exact
head-tail Fubini gives a reusable integral endpoint.  Its only analytic
hypothesis is integrability of the original full-tail integrand, while the
application-specific operator content is one explicit pointwise coherence
premise.

For the actual-error source, later application still has to prove the exact
ambient arithmetic cast, equality of the strict retained quotient classes,
operator coherence with the selected sector, and integrability of the
source integrand.  None of those facts, and no coverage or full-flow premise,
is inferred here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

private theorem definition538PhysicalNormalizedLineLabeling_nonroot_ge
    (M : LabeledMolecule) (s : ℕ)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (line : NonrootLine M.data.layers) :
    s ≤ (remark513PhysicalNormalizedLineLabeling M normalized line.1).1 := by
  have label_mem : M.labels line.1 ∈ M.labels.labelSet :=
    (M.labels.mem_labelSet (M.labels line.1)).2 ⟨line.1, rfl⟩
  rw [normalized] at label_mem
  have label_bounds := Finset.mem_Icc.mp label_mem
  have label_not_root :
      M.labels line.1 ∉ M.labels.rootLabelSet M.data.layers := by
    intro label_root
    obtain ⟨rootLine, root, sameLabel⟩ :=
      (M.labels.mem_rootLabelSet M.data.layers (M.labels line.1)).1
        label_root
    apply line.2
    have line_eq : rootLine = line.1 := M.labels.injective sameLabel
    simpa [line_eq] using root
  have s_lt_label : s < M.labels line.1 := by
    by_contra not_lt
    apply label_not_root
    rw [rootLabels]
    exact Finset.mem_Icc.mpr ⟨label_bounds.1, by omega⟩
  rw [remark513PhysicalNormalizedLineLabeling_apply_val]
  omega

/-- Restrict the physical normalized chart to the non-root lines.  A line
with physical coordinate `j - 1` is sent to `(j - 1) - s` in the block after
the first `s` root coordinates. -/
noncomputable def definition538PhysicalNormalizedNonrootLineFinEquiv
    (M : LabeledMolecule) (s : ℕ)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    NonrootLine M.data.layers ≃ Fin (M.data.incidence.lineCount - s) where
  toFun line := by
    let labels := remark513PhysicalNormalizedLineLabeling M normalized
    refine ⟨(labels line.1).1 - s, ?_⟩
    have lower : s ≤ (labels line.1).1 :=
      definition538PhysicalNormalizedLineLabeling_nonroot_ge
        M s normalized rootLabels line
    have upper : (labels line.1).1 < M.data.incidence.lineCount :=
      (labels line.1).2
    omega
  invFun index := by
    let labels := remark513PhysicalNormalizedLineLabeling M normalized
    have s_le_particle : s ≤ M.data.incidence.particleLineNumber :=
      rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
        M s rootLabels
    have s_le_count : s ≤ M.data.incidence.lineCount := by
      rw [← M.data.incidence.particleLineNumber_eq_lineCount]
      exact s_le_particle
    let coordinate : Fin M.data.incidence.lineCount :=
      ⟨s + index.1, by omega⟩
    let line := labels.symm coordinate
    refine ⟨line, ?_⟩
    intro root
    have root_mem : M.labels line ∈ Finset.Icc 1 s := by
      rw [← rootLabels]
      exact (M.labels.mem_rootLabelSet M.data.layers (M.labels line)).2
        ⟨line, root, rfl⟩
    have root_bounds := Finset.mem_Icc.mp root_mem
    have coordinate_eq : labels line = coordinate :=
      labels.apply_symm_apply coordinate
    have coordinate_value := congrArg Fin.val coordinate_eq
    rw [remark513PhysicalNormalizedLineLabeling_apply_val] at coordinate_value
    change M.labels line - 1 = s + index.1 at coordinate_value
    omega
  left_inv line := by
    let labels := remark513PhysicalNormalizedLineLabeling M normalized
    have lower : s ≤ (labels line.1).1 :=
      definition538PhysicalNormalizedLineLabeling_nonroot_ge
        M s normalized rootLabels line
    apply Subtype.ext
    apply labels.injective
    rw [labels.apply_symm_apply]
    apply Fin.ext
    change s + ((labels line.1).1 - s) = (labels line.1).1
    omega
  right_inv index := by
    let labels := remark513PhysicalNormalizedLineLabeling M normalized
    have s_le_particle : s ≤ M.data.incidence.particleLineNumber :=
      rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
        M s rootLabels
    have s_le_count : s ≤ M.data.incidence.lineCount := by
      rw [← M.data.incidence.particleLineNumber_eq_lineCount]
      exact s_le_particle
    let coordinate : Fin M.data.incidence.lineCount :=
      ⟨s + index.1, by omega⟩
    apply Fin.ext
    change (labels (labels.symm coordinate)).1 - s = index.1
    rw [labels.apply_symm_apply]
    change (s + index.1) - s = index.1
    omega

/-- The standard non-root block as the exact molecule non-root phase
configuration carrier in the physical normalized chart. -/
noncomputable def
    definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
    (d : ℕ) (M : LabeledMolecule) (s : ℕ)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    Boltzmann.Configuration d (M.data.incidence.lineCount - s) ≃ᵐ
      MoleculeNonrootConfiguration d M.data :=
  MeasurableEquiv.piCongrLeft
    (fun _ : NonrootLine M.data.layers ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalNormalizedNonrootLineFinEquiv
      M s normalized rootLabels).symm

/-- The non-root configuration chart reads the physical normalized
coordinate of each non-root line. -/
@[simp] theorem
    definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv_apply
    {d s : ℕ} (M : LabeledMolecule)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (configuration :
      Boltzmann.Configuration d (M.data.incidence.lineCount - s))
    (line : NonrootLine M.data.layers) :
    definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
        d M s normalized rootLabels configuration line =
      configuration
        (definition538PhysicalNormalizedNonrootLineFinEquiv
          M s normalized rootLabels line) := by
  change (Equiv.piCongrLeft
    (fun _ : NonrootLine M.data.layers ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalNormalizedNonrootLineFinEquiv
      M s normalized rootLabels).symm) configuration line = _
  rw [Equiv.piCongrLeft_apply]
  simp

/-- The physical normalized non-root chart preserves the literal product
phase volume. -/
theorem
    measurePreserving_definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
    (d : ℕ) (M : LabeledMolecule) (s : ℕ)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    MeasurePreserving
      (definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
        d M s normalized rootLabels) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : NonrootLine M.data.layers ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalNormalizedNonrootLineFinEquiv
      M s normalized rootLabels).symm

/-- Assemble a paper root point and one standard non-root head block in the
canonical physical normalized molecule chart. -/
def definition538PhysicalNormalizedFixedRootHeadAssembly
    {d s : ℕ} (M : LabeledMolecule)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s)
    (head : Boltzmann.Configuration d (M.data.incidence.lineCount - s)) :
    Boltzmann.Configuration d M.data.incidence.lineCount :=
  assembleMoleculeConfiguration
    (remark513PhysicalNormalizedLineLabeling M normalized)
    (remark513PaperConfigurationToMoleculeRoot M s rootLabels z,
      definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
        d M s normalized rootLabels head)

/-- The same fixed-root/head configuration written directly in standard
zero-based finite coordinates. -/
def definition538PhysicalNormalizedFixedRootHeadStandardConfiguration
    {d s : ℕ} (M : LabeledMolecule)
    (z : PaperConfiguration d s)
    (head : Boltzmann.Configuration d (M.data.incidence.lineCount - s)) :
    Boltzmann.Configuration d M.data.incidence.lineCount :=
  fun index ↦
    if rootCoordinate : index.1 < s then
      paperConfigurationToConfiguration z ⟨index.1, rootCoordinate⟩
    else
      head ⟨index.1 - s, by omega⟩

/-- The fixed-root physical assembly square commutes pointwise: the physical
chart is exactly the first-`s` paper root block followed by the non-root head
block. -/
theorem definition538PhysicalNormalizedFixedRootHeadAssembly_eq_standard
    {d s : ℕ} (M : LabeledMolecule)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s)
    (head : Boltzmann.Configuration d (M.data.incidence.lineCount - s)) :
    definition538PhysicalNormalizedFixedRootHeadAssembly
        M normalized rootLabels z head =
      definition538PhysicalNormalizedFixedRootHeadStandardConfiguration
        M z head := by
  let labels := remark513PhysicalNormalizedLineLabeling M normalized
  funext index
  let line := labels.symm index
  have line_index : labels line = index := labels.apply_symm_apply index
  by_cases root : M.data.layers.IsRootLine line
  · have root_mem : M.labels line ∈ Finset.Icc 1 s := by
      rw [← rootLabels]
      exact (M.labels.mem_rootLabelSet M.data.layers (M.labels line)).2
        ⟨line, root, rfl⟩
    have root_bounds := Finset.mem_Icc.mp root_mem
    have index_value : index.1 = M.labels line - 1 := by
      calc
        index.1 = (labels line).1 := congrArg Fin.val line_index.symm
        _ = M.labels line - 1 :=
          remark513PhysicalNormalizedLineLabeling_apply_val
            M normalized line
    have index_lt_s : index.1 < s := by omega
    have labels_line_lt_s : (labels line).1 < s := by
      rw [line_index]
      exact index_lt_s
    rw [show definition538PhysicalNormalizedFixedRootHeadAssembly
          M normalized rootLabels z head index =
        assembleMoleculeConfiguration labels
          (remark513PaperConfigurationToMoleculeRoot M s rootLabels z,
            definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
              d M s normalized rootLabels head) index by rfl]
    rw [← line_index,
      assembleMoleculeConfiguration_root_apply labels
        (remark513PaperConfigurationToMoleculeRoot M s rootLabels z)
        (definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
          d M s normalized rootLabels head) ⟨line, root⟩]
    rw [show
      definition538PhysicalNormalizedFixedRootHeadStandardConfiguration
          M z head (labels line) =
        paperConfigurationToConfiguration z
          ⟨(labels line).1, labels_line_lt_s⟩ by
      simp [definition538PhysicalNormalizedFixedRootHeadStandardConfiguration,
        labels_line_lt_s]]
    rw [paperConfigurationToConfiguration_apply]
    apply congrArg z
    apply Subtype.ext
    rw [remark513RootLineEquivPaperParticleLabel_apply_val]
    change M.labels line = (labels line).1 + 1
    rw [line_index]
    omega
  · let nonroot : NonrootLine M.data.layers := ⟨line, root⟩
    have lower_line : s ≤ (labels line).1 :=
      definition538PhysicalNormalizedLineLabeling_nonroot_ge
        M s normalized rootLabels nonroot
    have lower_index : s ≤ index.1 := by
      rw [← line_index]
      exact lower_line
    rw [show definition538PhysicalNormalizedFixedRootHeadAssembly
          M normalized rootLabels z head index =
        assembleMoleculeConfiguration labels
          (remark513PaperConfigurationToMoleculeRoot M s rootLabels z,
            definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
              d M s normalized rootLabels head) index by rfl]
    rw [← line_index,
      assembleMoleculeConfiguration_nonroot_apply labels
        (remark513PaperConfigurationToMoleculeRoot M s rootLabels z)
        (definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
          d M s normalized rootLabels head) nonroot,
      definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv_apply]
    rw [show
      definition538PhysicalNormalizedFixedRootHeadStandardConfiguration
          M z head (labels line) =
        head ⟨(labels line).1 - s, by omega⟩ by
      simp [definition538PhysicalNormalizedFixedRootHeadStandardConfiguration,
        not_lt.mpr lower_line]]
    apply congrArg head
    apply Fin.ext
    rfl

/-- Exact full-tail Fubini followed by the physical normalized non-root
coordinate change.

The pointwise premise is the sole application-specific input: it identifies
the original source integrand after the literal head-tail split with an
operator integrand evaluated at the fixed-root molecule assembly. -/
theorem
    definition538_integral_configuration_eq_physicalNormalized_nonroot_tail_integral
    {d s k : ℕ} (M : LabeledMolecule)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s)
    (sourceIntegrand : Boltzmann.Configuration d
      ((M.data.incidence.lineCount - s) + k) → ℝ)
    (targetIntegrand : Boltzmann.Configuration d
        M.data.incidence.lineCount →
      Boltzmann.Configuration d k → ℝ)
    (sourceIntegrable : Integrable sourceIntegrand)
    (pointwise : ∀
      (head : Boltzmann.Configuration d
        (M.data.incidence.lineCount - s))
      (tail : Boltzmann.Configuration d k),
      sourceIntegrand
          (Boltzmann.Statistical.appendConfiguration head tail) =
        targetIntegrand
          (definition538PhysicalNormalizedFixedRootHeadAssembly
            M normalized rootLabels z head) tail) :
    (∫ fullTail : Boltzmann.Configuration d
        ((M.data.incidence.lineCount - s) + k),
      sourceIntegrand fullTail ∂volume) =
      ∫ nonroot : MoleculeNonrootConfiguration d M.data,
        ∫ tail : Boltzmann.Configuration d k,
          targetIntegrand
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M normalized)
              (remark513PaperConfigurationToMoleculeRoot
                M s rootLabels z, nonroot)) tail
          ∂volume ∂volume := by
  let nonrootChart :=
    definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
      d M s normalized rootLabels
  let targetSlice : MoleculeNonrootConfiguration d M.data → ℝ :=
    fun nonroot ↦
      ∫ tail : Boltzmann.Configuration d k,
        targetIntegrand
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M normalized)
            (remark513PaperConfigurationToMoleculeRoot
              M s rootLabels z, nonroot)) tail ∂volume
  calc
    (∫ fullTail : Boltzmann.Configuration d
        ((M.data.incidence.lineCount - s) + k),
      sourceIntegrand fullTail ∂volume) =
        ∫ head : Boltzmann.Configuration d
            (M.data.incidence.lineCount - s),
          ∫ tail : Boltzmann.Configuration d k,
            sourceIntegrand
              (Boltzmann.Statistical.appendConfiguration head tail)
            ∂volume ∂volume :=
      definition538_integral_configuration_eq_head_tail_integral
        sourceIntegrand sourceIntegrable
    _ = ∫ head : Boltzmann.Configuration d
            (M.data.incidence.lineCount - s),
          ∫ tail : Boltzmann.Configuration d k,
            targetIntegrand
              (definition538PhysicalNormalizedFixedRootHeadAssembly
                M normalized rootLabels z head) tail
            ∂volume ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with head
      apply integral_congr_ae
      filter_upwards [] with tail
      exact pointwise head tail
    _ = ∫ head : Boltzmann.Configuration d
            (M.data.incidence.lineCount - s),
          targetSlice (nonrootChart head) ∂volume := by
      rfl
    _ = ∫ nonroot : MoleculeNonrootConfiguration d M.data,
          targetSlice nonroot ∂volume :=
      (measurePreserving_definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
        d M s normalized rootLabels).integral_comp' targetSlice
    _ = ∫ nonroot : MoleculeNonrootConfiguration d M.data,
        ∫ tail : Boltzmann.Configuration d k,
          targetIntegrand
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M normalized)
              (remark513PaperConfigurationToMoleculeRoot
                M s rootLabels z, nonroot)) tail
          ∂volume ∂volume := by
      rfl

end

end Boltzmann.HardSphere
