module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointBirthChart
public import Boltzmann.HardSphere.Section5InitialGainFullSourceHistoryCoordinates
public import Boltzmann.HardSphere.Section5StructuralSpliceNonrootMeasure

/-!
# The original current/history output chart of the actual appended source

The current configuration is split at the literal retained labels H. Its H
coordinates and the unchanged original history assemble the lower candidate
through the already proved structural nonroot chart. The remaining current
coordinates are exactly TopBorn. The shared pure birth-coordinate chart then
assembles the SAME appended candidate, without a birth-time shear. All maps
preserve volume. This is a coordinate identity, not a dynamics or source-mass
assumption; the original history and every original piece owner are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointOutputChart
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourcePaperSum Section5InitialGainRecursiveSource
open Section5InitialGainFullSourcePaperHistory Section5InitialGainFullSourceHistoryCoordinates
open Section5InitialGainGeometricHistoryProduct
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5SpliceMeasure
open Section6ActualTruncationPreviousCorrelationSource
open Section6ActualPositiveLayerTruncationJointBirthChart
open scoped NNReal ENNReal
noncomputable section

private theorem retained_positive {q : ℕ} (G : RetainedSets q) :
    ∀ label ∈ G.1, 1 ≤ label :=
  fun _ member => (Finset.mem_Icc.mp (G.2 member)).1

private instance bornFintype {ell s : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :
    Fintype (actualJointBirthTopBorn M roots H) := by
  classical
  dsimp only [actualJointBirthTopBorn]
  infer_instance

private instance bornConfigurationMeasureSpace {d ell s : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :
    MeasureSpace (actualJointBirthTopBorn M roots H → PhasePoint d) :=
  MeasureSpace.pi

section CurrentCoordinates
variable {ell s : ℕ}
  (M : Definition57OneLayerMolecule ell)
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)

private def retainedTopNames :
    {line : (actualJointBirthTop M roots).data.incidence.Line //
      (actualJointBirthTop M roots).labels line ∈ H.1} ≃ {label : ℕ // label ∈ H.1} :=
  Equiv.ofBijective (fun line => ⟨(actualJointBirthTop M roots).labels line.1, line.2⟩) ⟨by
    intro first second same
    apply Subtype.ext
    exact (actualJointBirthTop M roots).labels.injective (congrArg Subtype.val same), by
    intro label
    have member : label.1 ∈ (actualJointBirthTop M roots).labels.labelSet := by
      rw [remark513CanonicalOneLayerNormalizedLabelSet M s roots]
      change label.1 ∈ Finset.Icc 1 M.molecule.data.incidence.particleLineNumber
      rw [M.molecule.data.incidence.particleLineNumber_eq_lineCount]
      exact H.2 label.2
    obtain ⟨line, named⟩ :=
      ((actualJointBirthTop M roots).labels.mem_labelSet label.1).mp member
    refine ⟨⟨line, ?_⟩, Subtype.ext named⟩
    rw [named]
    exact label.2⟩

private def currentLineChart {d : ℕ} :
    Configuration d M.molecule.data.incidence.lineCount ≃ᵐ
      ((actualJointBirthTop M roots).data.incidence.Line → PhasePoint d) :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
    (remark513CanonicalPhysicalNormalizedLineLabeling M s roots).symm

private theorem currentLineChart_preserving {d : ℕ} :
    MeasurePreserving (currentLineChart (d := d) M roots) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => PhasePoint d)
    (remark513CanonicalPhysicalNormalizedLineLabeling M s roots).symm

private theorem currentLineChart_read {d : ℕ}
    (current : Configuration d M.molecule.data.incidence.lineCount)
    (line : (actualJointBirthTop M roots).data.incidence.Line) :
    currentLineChart M roots current line =
      current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line) := by
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (remark513CanonicalPhysicalNormalizedLineLabeling M s roots).symm
    (β := fun _ : (actualJointBirthTop M roots).data.incidence.Line => PhasePoint d) current
      (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line)
  rw [Equiv.symm_apply_apply] at read
  exact read

private def currentSplitChart {d : ℕ} :
    Configuration d M.molecule.data.incidence.lineCount ≃ᵐ
      LabelConfiguration d H.1 × (actualJointBirthTopBorn M roots H → PhasePoint d) :=
  ((currentLineChart (d := d) M roots).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => PhasePoint d)
      (fun line => (actualJointBirthTop M roots).labels line ∈ H.1))).trans
        ((MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d) (retainedTopNames M roots H)).prodCongr
          (MeasurableEquiv.refl _))

private theorem currentSplitChart_preserving {d : ℕ} :
    MeasurePreserving (currentSplitChart (d := d) M roots H) volume volume :=
  ((volume_measurePreserving_piCongrLeft (fun _ => PhasePoint d)
    (retainedTopNames M roots H)).prod (MeasurePreserving.id volume)).comp
      ((volume_preserving_piEquivPiSubtypeProd
        (fun _ : (actualJointBirthTop M roots).data.incidence.Line => PhasePoint d)
        (fun line => (actualJointBirthTop M roots).labels line ∈ H.1)).comp
          (currentLineChart_preserving M roots))

private theorem currentSplitChart_root_read {d : ℕ}
    (current : Configuration d M.molecule.data.incidence.lineCount) :
    (currentSplitChart M roots H current).1 = retainedRootConfiguration H current := by
  funext label
  have splitRead : (currentSplitChart M roots H current).1 label =
      currentLineChart M roots current ((retainedTopNames M roots H).symm label).1 := by
    have read := MeasurableEquiv.piCongrLeft_apply_apply (retainedTopNames M roots H)
      (β := fun _ : {label : ℕ // label ∈ H.1} => PhasePoint d)
      (fun line => currentLineChart M roots current line.1)
      ((retainedTopNames M roots H).symm label)
    rw [Equiv.apply_symm_apply] at read
    exact read
  rw [splitRead, currentLineChart_read]
  change current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots
      ((retainedTopNames M roots H).symm label).1) =
    (paperConfigurationMeasurableEquiv d M.molecule.data.incidence.lineCount).symm current
      ⟨label.1, H.2 label.2⟩
  rw [paperConfigurationMeasurableEquiv_symm_apply]
  have named : (actualJointBirthTop M roots).labels
      ((retainedTopNames M roots H).symm label).1 = label.1 :=
    congrArg Subtype.val ((retainedTopNames M roots H).apply_symm_apply label)
  apply congrArg current
  apply Fin.ext
  change (actualJointBirthTop M roots).labels
      ((retainedTopNames M roots H).symm label).1 - 1 = label.1 - 1
  rw [named]

private theorem currentSplitChart_terminal_read {d : ℕ}
    (current : Configuration d M.molecule.data.incidence.lineCount)
    (line : actualJointBirthTopBorn M roots H) :
    (currentSplitChart M roots H current).2 line =
      current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1) :=
  currentLineChart_read M roots current line.1

end CurrentCoordinates

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L}

section LowerCoordinates
variable {G : Finset ℕ} (source : FullSource parameters i G)

private abbrev lowerData := equation588CandidateMoleculeData (actualJointBirthLowerSequence source)

private def lowerNonrootCoordinates {d : ℕ} :
    (∀ piece : PositiveCumulantLayerIndex i.1,
      MoleculeNonrootConfiguration d
        ((actualJointBirthLowerSequence source).pieces piece).1.data) ≃ᵐ
      MoleculeNonrootConfiguration d (lowerData source) :=
  Classical.choose (structuralSplice_nonrootVolume_epsilon_and_finalShear
    (actualJointBirthLowerSequence source) d parameters.epsilon parameters.epsilon_positive)

private theorem lowerNonrootCoordinates_owners {d : ℕ}
    (z : ∀ piece : PositiveCumulantLayerIndex i.1,
      MoleculeNonrootConfiguration d
        ((actualJointBirthLowerSequence source).pieces piece).1.data)
    (piece : PositiveCumulantLayerIndex i.1)
    (line : NonrootLine ((actualJointBirthLowerSequence source).pieces piece).1.data.layers) :
    ∃ target : NonrootLine (lowerData source).layers,
      target.1 = equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) piece line.1 ∧
      lowerNonrootCoordinates source z target = z piece line :=
  (Classical.choose_spec (structuralSplice_nonrootVolume_epsilon_and_finalShear
    (actualJointBirthLowerSequence source) d parameters.epsilon parameters.epsilon_positive)).1 z piece line

private theorem lowerNonrootCoordinates_preserving {d : ℕ} :
    MeasurePreserving (lowerNonrootCoordinates (d := d) source) volume volume :=
  (Classical.choose_spec (structuralSplice_nonrootVolume_epsilon_and_finalShear
    (actualJointBirthLowerSequence source) d parameters.epsilon parameters.epsilon_positive)).2.1

variable (positiveG : ∀ label ∈ G, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) (fA : ApproximateOneParticleDensity d)
  (convention : InitialLinkBoundaryConvention)

private def lowerHistoryChart :
    (∀ piece : PositiveCumulantLayerIndex i.1,
      MoleculeNonrootConfiguration d
        ((actualJointBirthLowerSequence source).pieces piece).1.data) ≃ᵐ
      History source.1 d i.1 le_rfl :=
  fullSourcePiecesToHistory source.1 source.2 positiveG hd
    parameters.epsilon_positive parameters.tau fA (fun _ => convention)

private theorem lowerHistoryChart_preserving :
    MeasurePreserving (lowerHistoryChart source positiveG hd fA convention) volume volume :=
  measurePreserving_fullSourcePiecesToHistory source.1 source.2 positiveG hd
    parameters.epsilon_positive parameters.tau fA (fun _ => convention)

private def lowerOutputChart :
    LabelConfiguration d G × History source.1 d i.1 le_rfl ≃ᵐ
      Configuration d (lowerData source).incidence.lineCount :=
  ((fullSourceLiteralRootChart (d := d) source.1).prodCongr
    ((lowerHistoryChart source positiveG hd fA convention).symm.trans
      (lowerNonrootCoordinates source))).trans
        (moleculeConfigurationSplitMeasurableEquiv d (lowerData source) Identity.equivFin).symm

private theorem lowerOutputChart_preserving :
    MeasurePreserving (lowerOutputChart source positiveG hd fA convention) volume volume := by
  have nonroot : MeasurePreserving
      ((lowerHistoryChart source positiveG hd fA convention).symm.trans (lowerNonrootCoordinates source))
      volume volume :=
    (lowerNonrootCoordinates_preserving source).comp
      ((lowerHistoryChart_preserving source positiveG hd fA convention).symm
        (lowerHistoryChart source positiveG hd fA convention))
  exact ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d (lowerData source)
    Identity.equivFin).symm
      (moleculeConfigurationSplitMeasurableEquiv d (lowerData source) Identity.equivFin)).comp
        ((measurePreserving_fullSourceLiteralRootChart (d := d) source.1).prod nonroot)

private theorem lowerOutputChart_history_read
    (input : LabelConfiguration d G × History source.1 d i.1 le_rfl) :
    fullSourceHistoryCoordinates source.1 source.2 positiveG hd
        parameters.epsilon_positive parameters.tau fA (fun _ => convention)
        (lowerOutputChart source positiveG hd fA convention input) =
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
        (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1) input.1,
          input.2) := by
  have assembled : lowerOutputChart source positiveG hd fA convention input =
      assembleMoleculeConfiguration Identity.equivFin
        (fullSourceLiteralRootChart source.1 input.1,
          lowerNonrootCoordinates source ((lowerHistoryChart source positiveG hd fA convention).symm input.2)) :=
    moleculeConfigurationSplitMeasurableEquiv_symm_apply d (lowerData source) Identity.equivFin _
  rw [assembled]
  have read := fullSourceHistoryCoordinates_read source.1 source.2 positiveG hd
    parameters.epsilon_positive parameters.tau fA (fun _ => convention)
    (lowerNonrootCoordinates source) (lowerNonrootCoordinates_owners source) input.1
      ((lowerHistoryChart source positiveG hd fA convention).symm input.2)
  change _ = (_, lowerHistoryChart source positiveG hd fA convention
    ((lowerHistoryChart source positiveG hd fA convention).symm input.2)) at read
  rw [MeasurableEquiv.apply_symm_apply] at read
  exact read

private theorem lowerOutputChart_nonroot_read
    (input : LabelConfiguration d G × History source.1 d i.1 le_rfl)
    (piece : PositiveCumulantLayerIndex i.1)
    (line : NonrootLine ((actualJointBirthLowerSequence source).pieces piece).1.data.layers) :
    lowerOutputChart source positiveG hd fA convention input
        (Identity.equivFin (equation588PieceLineToCandidateRaw
          (actualJointBirthLowerSequence source) piece line.1)) =
      (lowerHistoryChart source positiveG hd fA convention).symm input.2 piece line := by
  obtain ⟨target, named, read⟩ := lowerNonrootCoordinates_owners source
    ((lowerHistoryChart source positiveG hd fA convention).symm input.2) piece line
  have assembled : lowerOutputChart source positiveG hd fA convention input =
      assembleMoleculeConfiguration Identity.equivFin
        (fullSourceLiteralRootChart source.1 input.1,
          lowerNonrootCoordinates source ((lowerHistoryChart source positiveG hd fA convention).symm input.2)) :=
    moleculeConfigurationSplitMeasurableEquiv_symm_apply d (lowerData source) Identity.equivFin _
  rw [assembled]
  change assembleMoleculeConfiguration Identity.equivFin
    (fullSourceLiteralRootChart source.1 input.1,
      lowerNonrootCoordinates source ((lowerHistoryChart source positiveG hd fA convention).symm input.2))
        (Identity.equivFin (equation588PieceLineToCandidateRaw
          (actualJointBirthLowerSequence source) piece line.1)) = _
  rw [← named, assembleMoleculeConfiguration_nonroot_apply, read]

end LowerCoordinates

variable {s : ℕ}
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)
  {d : ℕ} (hd : 2 ≤ d) (fA : ApproximateOneParticleDensity d)
  (convention : InitialLinkBoundaryConvention)

private def reorderChart :
    (LabelConfiguration d H.1 × (actualJointBirthTopBorn M roots H → PhasePoint d)) ×
        History source.1 d i.1 le_rfl ≃ᵐ
      (LabelConfiguration d H.1 × History source.1 d i.1 le_rfl) ×
        (actualJointBirthTopBorn M roots H → PhasePoint d) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private theorem reorderChart_preserving :
    MeasurePreserving (reorderChart M roots H source (d := d)) volume volume := by
  let Root := LabelConfiguration d H.1
  let Born := actualJointBirthTopBorn M roots H → PhasePoint d
  let Past := History source.1 d i.1 le_rfl
  have first : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (Root × Born) × Past ≃ᵐ Root × (Born × Past))
      volume volume := volume_preserving_prodAssoc
  have middle : MeasurePreserving
      ((MeasurableEquiv.refl Root).prodCongr
        (MeasurableEquiv.prodComm : Born × Past ≃ᵐ Past × Born)) volume volume :=
    (MeasurePreserving.id volume).prod
      (MeasureTheory.Measure.measurePreserving_swap
        (μ := (volume : Measure Born)) (ν := (volume : Measure Past)))
  have last : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (Root × Past) × Born ≃ᵐ Root × (Past × Born)).symm
      volume volume :=
    volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc
  exact last.comp (middle.comp first)

variable (nextBound : i.1 + 1 ≤ parameters.L)

/-- The unchanged original joint current/history coordinates are the SAME
appended candidate's output coordinates. There is no time shear in this map. -/
def actualPositiveLayerTruncationJointOutputChart :
    Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl ≃ᵐ
      Configuration d (equation588CandidateMoleculeData
        (actualJointBirthSequence nextBound M roots H source)).incidence.lineCount :=
  ((currentSplitChart M roots H).prodCongr (MeasurableEquiv.refl _)).trans
    ((reorderChart M roots H source).trans
      (((lowerOutputChart source (retained_positive H) hd fA convention).prodCongr (MeasurableEquiv.refl _)).trans
        (actualJointBirthCoordinateEquiv nextBound M roots H source)))

/-- All original current/history coordinates are kept, with their original
product volume, in the actual joint output chart. -/
theorem measurePreserving_actualPositiveLayerTruncationJointOutputChart :
    MeasurePreserving
      (actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound)
      volume volume :=
  (measurePreserving_actualJointBirthCoordinateEquiv nextBound M roots H source).comp
    (((lowerOutputChart_preserving source (retained_positive H) hd fA convention).prod (MeasurePreserving.id volume)).comp
      ((reorderChart_preserving M roots H source).comp
        ((currentSplitChart_preserving M roots H).prod (MeasurePreserving.id volume))))

/-- Projecting the SAME whole output to its lower candidate recovers the
literal H root reader and the complete unchanged original history. -/
theorem actualPositiveLayerTruncationJointOutputChart_history
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl) :
    fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
        parameters.epsilon_positive parameters.tau fA (fun _ => convention)
        ((actualJointBirthCoordinateEquiv nextBound M roots H source).symm
          (actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input)).1 =
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
        (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
        (retainedRootConfiguration H input.1), input.2) := by
  change fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
    parameters.epsilon_positive parameters.tau fA (fun _ => convention)
      ((actualJointBirthCoordinateEquiv nextBound M roots H source).symm
        (actualJointBirthCoordinateEquiv nextBound M roots H source
          (lowerOutputChart source (retained_positive H) hd fA convention
            ((currentSplitChart M roots H input.1).1, input.2),
              (currentSplitChart M roots H input.1).2))).1 = _
  rw [MeasurableEquiv.symm_apply_apply, lowerOutputChart_history_read, currentSplitChart_root_read]

/-- Every original piece nonroot owner is read from the original history,
at the same lower line inside the SAME appended whole. -/
theorem actualPositiveLayerTruncationJointOutputChart_nonroot
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl)
    (piece : PositiveCumulantLayerIndex i.1)
    (line : NonrootLine ((actualJointBirthLowerSequence source).pieces piece).1.data.layers) :
    actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input
      (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source
        (.inl (equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) piece line.1)))) =
      (fullSourcePiecesToHistory source.1 source.2 (retained_positive H) hd
        parameters.epsilon_positive parameters.tau fA (fun _ => convention)).symm input.2 piece line := by
  change actualJointBirthCoordinateEquiv nextBound M roots H source
    (lowerOutputChart source (retained_positive H) hd fA convention
      ((currentSplitChart M roots H input.1).1, input.2),
        (currentSplitChart M roots H input.1).2)
      (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source (.inl
        (equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) piece line.1)))) = _
  rw [actualJointBirthCoordinateEquiv_lower]
  exact lowerOutputChart_nonroot_read source (retained_positive H) hd fA convention _ piece line

/-- The original terminal lines outside H retain their SAME current
physical coordinates. The output chart does not pull them back in time. -/
theorem actualPositiveLayerTruncationJointOutputChart_terminal
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl)
    (line : actualJointBirthTopBorn M roots H) :
    actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input
      (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source (.inr line))) =
        input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1) := by
  change actualJointBirthCoordinateEquiv nextBound M roots H source
    (lowerOutputChart source (retained_positive H) hd fA convention
      ((currentSplitChart M roots H input.1).1, input.2),
        (currentSplitChart M roots H input.1).2)
      (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source (.inr line))) = _
  rw [actualJointBirthCoordinateEquiv_terminal, currentSplitChart_terminal_read]

/-- An original lower output with the exact literal history reader is the
lower coordinate in the SAME joint output assembly. This uniqueness reader
is consumed by the all-predecessor original source-fiber composition. -/
theorem actualPositiveLayerTruncationJointOutputChart_of_history_read
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl)
    (output : Configuration d (equation588CandidateMoleculeData
      (actualJointBirthLowerSequence source)).incidence.lineCount)
    (read : fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
        parameters.epsilon_positive parameters.tau fA (fun _ => convention) output =
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
        (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
        (retainedRootConfiguration H input.1), input.2)) :
    actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input =
      actualJointBirthCoordinateEquiv nextBound M roots H source
        (output, fun line => input.1
          (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1)) := by
  obtain ⟨point, pointRead⟩ := (lowerOutputChart source (retained_positive H) hd fA convention).surjective output
  have equality := (lowerOutputChart_history_read source (retained_positive H) hd fA convention point).symm.trans
    ((congrArg (fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
      parameters.epsilon_positive parameters.tau fA (fun _ => convention)) pointRead).trans read)
  have sameRoot : point.1 = retainedRootConfiguration H input.1 := by
    funext label
    have member : label.1 ∈
        (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).roots
          (equation587TerminalRootIndex i) := by
      rw [(Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).terminalRoot_eq]
      exact label.2
    exact congrFun (congrArg Prod.fst equality) ⟨label.1, member⟩
  have sameHistory : point.2 = input.2 := congrArg Prod.snd equality
  have pointEq : point = (retainedRootConfiguration H input.1, input.2) := Prod.ext sameRoot sameHistory
  have lowerEq : lowerOutputChart source (retained_positive H) hd fA convention
      (retainedRootConfiguration H input.1, input.2) = output := by
    rw [← pointEq]
    exact pointRead
  change actualJointBirthCoordinateEquiv nextBound M roots H source
    (lowerOutputChart source (retained_positive H) hd fA convention
      ((currentSplitChart M roots H input.1).1, input.2),
        (currentSplitChart M roots H input.1).2) = _
  apply congrArg (actualJointBirthCoordinateEquiv nextBound M roots H source)
  apply Prod.ext
  · rw [currentSplitChart_root_read]
    exact lowerEq
  · funext line
    exact currentSplitChart_terminal_read M roots H input.1 line

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointOutputChart
