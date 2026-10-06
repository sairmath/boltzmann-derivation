module

public import Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorSourceInjection
public import Boltzmann.HardSphere.Section5FirstPieceInitialForestDynamics
public import Boltzmann.HardSphere.Section5GeometricCSourceNaturality
public import Boltzmann.HardSphere.Section5ActualSingleOrbitIntegrable

/-!
# A given first error forest from native PAPER to its chosen positive row

The complete original native PAPER operator is compared with the geometric
operator after attaching the same forest. Its exact line isomorphism to the
already selected error source transports every previous coordinate and every
forest-edge boundary. The result is at the same literal original root, with
the same epsilon factor and fA at time zero.

No initial-cumulant forest bound is asserted or assumed. No finite sum or
history integral is moved through a geometric positive integral. The usual
norm-of-integral inequality suffices for this one native term; no native or
geometric output L1 assertion is introduced here. The upper integral may be
infinite. The later single-piece/whole-sequence reader remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorPaperMajorant

open Classical MeasureTheory Boltzmann.Molecule
open Section5FirstPieceInitialForestErrorSourceInjection Section5FirstPieceInitialForestAttachment
open Section5FirstPieceInitialForestDynamics Section5InitialForestRelabeling
open Section5GeometricCSourceWeight Section5MarkedCoordinateRelabeling
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open Section5ActualAE.Topological
open scoped BigOperators NNReal ENNReal
noncomputable section

variable {caps : Definition57Parameters} {ell s : ℕ}
  (first : ell = 1) (source : Source caps ell s)

private abbrev representative (cls : Definition511FError caps ell s) :=
  definition511FErrorRemark513ChosenNormalizedRepresentative caps ell s cls

private def original : Definition57OneLayerMolecule 1 where
  molecule := (representative source.1.1).1
  layer_positive := le_rfl
  lowestLayer_eq := (representative source.1.1).2.1.2.1.1.trans first
  highestLayer_eq := (representative source.1.1).2.1.2.1.2.trans first

private abbrev linked := attached (original first source) source.2.2 source.2.1.2 source.1.2
private abbrev chosen := representative (chosenSource first source).1

private def linkedMember : Definition57ExactFError caps ell s :=
  ⟨(linked first source).molecule, by
    have old : Definition57ExactIsFErrorRepresentativeAtRoot caps 1 (Finset.Icc 1 s)
        (representative source.1.1).1 := by
      apply (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff caps 1 s _).mpr
      simpa only [first] using (representative source.1.1).2
    have good := ((attached_qualifications (original first source) source.2.2
      source.2.1.2 source.1.2 caps (Finset.Icc 1 s)).2.1).mpr old
    simpa only [first] using (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff caps 1 s _).mp good⟩

private def actualIso : LabeledMoleculeIso (linked first source).molecule (chosen first source).1 :=
  Classical.choice ((definition511FErrorClass_eq_iff caps ell s
    (linkedMember first source) (chosen first source)).mp
      (definition511FErrorClass_chosenNormalizedRepresentative caps ell s (chosenSource first source).1).symm)

private def names : LineLabeling (linked first source).molecule.data.incidence ℕ :=
  ⟨(actualIso first source).dataIso.incidenceIso.lineEquiv.toEmbedding.trans
    (chosen first source).1.labels.toEmbedding⟩

private theorem namedIncluded : (chosenSource first source).2.1.1 ⊆ (names first source).labelSet := by
  intro label belongs
  change label ∈ ((linked first source).molecule.labels.linesLabeledBy source.2.1.1).image
    (names first source) at belongs
  obtain ⟨line, _selected, rfl⟩ := Finset.mem_image.mp belongs
  exact ((names first source).mem_labelSet _).mpr ⟨line, rfl⟩

private theorem sameLines :
    (names first source).linesLabeledBy (chosenSource first source).2.1.1 =
      (linked first source).molecule.labels.linesLabeledBy source.2.1.1 := by
  ext line
  rw [(names first source).mem_linesLabeledBy]
  change (names first source) line ∈
    ((linked first source).molecule.labels.linesLabeledBy source.2.1.1).image (names first source) ↔ _
  simp only [Finset.mem_image, (names first source).injective.eq_iff, exists_eq_right]

private def previousNames : Equation571InitialVertex source.2.1.1 ≃
    Equation571InitialVertex (chosenSource first source).2.1.1 :=
  previousLabelEquiv (linked first source).molecule (names first source)
    source.2.1.1 (chosenSource first source).2.1.1 source.2.1.2
    (namedIncluded first source) (sameLines first source)

/-- The same original edgewise boundary on the actual chosen forest.
The edge bijection is exactly the one used to build chosenSource. -/
def chosenForestBoundary (boundary : source.2.2.Edge → InitialLinkBoundaryConvention) :
    (chosenSource first source).2.2.1.Edge → InitialLinkBoundaryConvention :=
  relabelBoundary source.2.2 (previousNames first source) boundary

private def originalInput {d : ℕ} (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : source.2.2.Edge → InitialLinkBoundaryConvention) :
    Configuration d (original first source).molecule.data.incidence.lineCount → ℝ :=
  sourceInput (original first source).molecule source.2.1.1 source.2.1.2
    (fun point => |fA 0 point|) (initialForestInput source.2.2 epsilon fA boundary)

private def chosenInput {d : ℕ} (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : source.2.2.Edge → InitialLinkBoundaryConvention) :
    Configuration d (chosen first source).1.data.incidence.lineCount → ℝ :=
  sourceInput (chosen first source).1 (chosenSource first source).2.1.1 (chosenSource first source).2.1.2
    (fun point => |fA 0 point|)
    (initialForestInput (chosenSource first source).2.2.1 epsilon fA (chosenForestBoundary first source boundary))

private theorem input_read {d : ℕ} (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : source.2.2.Edge → InitialLinkBoundaryConvention) :
    originalInput first source epsilon fA boundary ∘ (actualIso first source).dataIso.configurationEquiv d =
      chosenInput first source epsilon fA boundary := by
  let moved := relabel (linked first source).molecule (names first source)
  let prior := initialForestInput (chosenSource first source).2.2.1 epsilon fA
    (chosenForestBoundary first source boundary)
  have priorEq : prior = initialForestInput source.2.2 epsilon fA boundary ∘
      previousConfiguration (linked first source).molecule (names first source)
        source.2.1.1 (chosenSource first source).2.1.1 source.2.1.2
        (namedIncluded first source) (sameLines first source) := by
    funext phases
    exact initialForestInput_relabel source.2.2 (previousNames first source) epsilon fA boundary phases
  have renamed : sourceInput moved (chosenSource first source).2.1.1 (namedIncluded first source)
      (fun point => |fA 0 point|) prior = originalInput first source epsilon fA boundary := by
    rw [priorEq]
    exact sourceInput_relabel (linked first source).molecule (names first source)
      source.2.1.1 (chosenSource first source).2.1.1 source.2.1.2
      (namedIncluded first source) (sameLines first source) (fun point => |fA 0 point|)
      (initialForestInput source.2.2 epsilon fA boundary)
  let physical : PhysicalLabeledMoleculeIso moved (chosen first source).1 := {
    dataIso := (actualIso first source).dataIso
    label_map := fun _ => rfl }
  rw [← renamed]
  exact Section5GeometricCSourceNaturality.sourceInput_physicalIso physical
    (chosenSource first source).2.1.1 (namedIncluded first source) (chosenSource first source).2.1.2
    (fun point => |fA 0 point|) prior

private theorem input_nonnegative {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (fA : ApproximateOneParticleDensity d) (boundary : source.2.2.Edge → InitialLinkBoundaryConvention)
    (initial : Configuration d (original first source).molecule.data.incidence.lineCount) :
    0 ≤ originalInput first source epsilon fA boundary initial := by
  unfold originalInput sourceInput initialForestInput
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro line _
    split_ifs
    · exact zero_le_one
    · exact abs_nonneg _
  · apply mul_nonneg
    · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    · exact Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le)

private theorem rootFromLabels_preserving (M : LabeledMolecule) {Q : Finset ℕ}
    (roots : M.labels.rootLabelSet M.data.layers = Q) (d : ℕ) :
    MeasurePreserving (rootConfigurationFromLabels (d := d) M roots) volume volume := by
  let index := (LineLabeling.rootLineEquivRootLabelSet M).trans
    (Equiv.subtypeEquivRight (fun label => by rw [roots]))
  let chart := MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm
  have preserving := volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm
  have read : rootConfigurationFromLabels (d := d) M roots = chart := by
    funext root line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : RootLine M.data.layers => PhasePoint d) index.symm root (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    exact coordinate.symm
  rw [read]
  exact preserving

/-- At the original literal paper roots, a given complete native PAPER
forest term is bounded by the positive geometric row of the already chosen
error source. The same epsilon, time-zero factors and actual edge boundaries
are retained. ONE conull root set precedes all fA and boundary choices. -/
theorem ae_firstErrorForestPaper_chosenPositive_majorant
    (deleted : AllODeletedCMolecule (original first source).molecule.data)
    (chosenDeleted : AllODeletedCMolecule (chosen first source).1.data)
    {N : ℕ} (bounds : ∀ line, (original first source).molecule.labels line ∈ Finset.Icc 1 N)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing (original first source)) :
    ∀ᵐ root : LabelConfiguration d (Finset.Icc 1 s) ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d) (boundary : source.2.2.Edge → InitialLinkBoundaryConvention),
        ENNReal.ofReal |associatedIntegralEpsilonFactor d (original first source).molecule.data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d (original first source).molecule.data,
            phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
              (fun initial => canonicalNativePaperWeight (original first source) deleted bounds hd positive
                caps.Lambda caps.Gamma tau index initial * originalInput first source epsilon fA boundary initial)
              (assembleMoleculeConfiguration Identity.equivFin
                (rootConfigurationFromLabels (original first source).molecule
                  (representative source.1.1).2.1.2.2.1 root, nonroot)))| ≤
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (chosen first source).1.data epsilon) *
            (∫⁻ nonroot : MoleculeNonrootConfiguration d (chosen first source).1.data, ENNReal.ofReal
              (geometricUnsignedOperator chosenDeleted Identity.equivFin hd positive tau
                (chosenInput first source epsilon fA boundary)
                (assembleMoleculeConfiguration Identity.equivFin
                  (rootConfigurationFromLabels (chosen first source).1 (chosen first source).2.1.2.2.1 root, nonroot)))) := by
  let old := (original first source).molecule
  let target := (chosen first source).1
  let iso := (actualIso first source).dataIso
  let linkedDeleted := attachedDeleted (original first source) source.2.2 source.2.1.2 source.1.2 deleted
  have native := ae_originalPaperOperator_attached_geometric_bounds (original first source)
    source.2.2 source.2.1.2 source.1.2 deleted bounds
    (representative source.1.1).2.1.2.2.2.2.1 hd positive tau index
  have pulledNative := (moleculeDataIso_configurationEquiv_measurePreserving iso d).quasiMeasurePreserving.ae native
  have operators := Definition322GeometricOperatorNaturality.ae_geometricUnsignedOperator_iso iso
    linkedDeleted chosenDeleted Identity.equivFin Identity.equivFin
    iso.normalizedLineLabelingCompatible_canonical hd positive tau
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d target.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d target.data)) := Measure.pi.sigmaFinite _
  let split := moleculeConfigurationSplitMeasurableEquiv d target.data Identity.equivFin
  have inverse : MeasurePreserving split.symm
      ((volume : Measure (MoleculeRootConfiguration d target.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d target.data)))
      (volume : Measure (Configuration d target.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d target.data Identity.equivFin).symm split
  have sections := Measure.ae_ae_of_ae_prod (inverse.quasiMeasurePreserving.ae (pulledNative.and operators))
  filter_upwards [(rootFromLabels_preserving target (chosen first source).2.1.2.2.1 d).quasiMeasurePreserving.ae sections]
    with root good
  intro fA boundary
  let nativeAt := fun nonroot : MoleculeNonrootConfiguration d old.data =>
    phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
      (fun initial => canonicalNativePaperWeight (original first source) deleted bounds hd positive
        caps.Lambda caps.Gamma tau index initial * originalInput first source epsilon fA boundary initial)
      (assembleMoleculeConfiguration Identity.equivFin
        (rootConfigurationFromLabels old (representative source.1.1).2.1.2.2.1 root, nonroot))
  let targetAt := fun nonroot : MoleculeNonrootConfiguration d target.data =>
    geometricUnsignedOperator chosenDeleted Identity.equivFin hd positive tau
      (chosenInput first source epsilon fA boundary)
      (assembleMoleculeConfiguration Identity.equivFin
        (rootConfigurationFromLabels target (chosen first source).2.1.2.2.1 root, nonroot))
  have rootEq : iso.rootConfigurationMeasurableEquiv d
      (rootConfigurationFromLabels target (chosen first source).2.1.2.2.1 root) =
      rootConfigurationFromLabels old (representative source.1.1).2.1.2.2.1 root := by
    funext line
    rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
    apply congrArg root
    apply Subtype.ext
    exact (actualIso first source).rootLabel_map line.1 line.2
  have compared : ∀ᵐ nonroot : MoleculeNonrootConfiguration d target.data ∂volume,
      0 ≤ nativeAt (iso.nonrootConfigurationMeasurableEquiv d nonroot) ∧
        nativeAt (iso.nonrootConfigurationMeasurableEquiv d nonroot) ≤ targetAt nonroot := by
    filter_upwards [good] with nonroot laws
    have bound := laws.1 (originalInput first source epsilon fA boundary)
      (input_nonnegative first source positive fA boundary)
    have equal := laws.2 (originalInput first source epsilon fA boundary)
    have inputs : originalInput first source epsilon fA boundary ∘ iso.configurationEquiv d =
        chosenInput first source epsilon fA boundary := input_read first source epsilon fA boundary
    have renameOperator := congrArg
      (fun density : Configuration d target.data.incidence.lineCount → ℝ =>
        geometricUnsignedOperator chosenDeleted Identity.equivFin hd positive tau density
          (split.symm (rootConfigurationFromLabels target (chosen first source).2.1.2.2.1 root, nonroot))) inputs
    have result := And.intro bound.1 (bound.2.trans_eq (equal.trans renameOperator))
    have assembled : iso.configurationEquiv d
        (split.symm (rootConfigurationFromLabels target (chosen first source).2.1.2.2.1 root, nonroot)) =
        assembleMoleculeConfiguration Identity.equivFin
          (rootConfigurationFromLabels old (representative source.1.1).2.1.2.2.1 root,
            iso.nonrootConfigurationMeasurableEquiv d nonroot) := by
      change iso.configurationEquiv d (assembleMoleculeConfiguration Identity.equivFin
        (rootConfigurationFromLabels target (chosen first source).2.1.2.2.1 root, nonroot)) = _
      rw [iso.configurationEquiv_assemble_of_compatible d Identity.equivFin Identity.equivFin
        iso.normalizedLineLabelingCompatible_canonical, rootEq]
      rfl
    rw [assembled] at result
    exact result
  have integralEq : (∫ nonroot : MoleculeNonrootConfiguration d old.data, nativeAt nonroot) =
      ∫ nonroot : MoleculeNonrootConfiguration d target.data,
        nativeAt (iso.nonrootConfigurationMeasurableEquiv d nonroot) :=
    (iso.integral_comp_nonrootConfigurationMeasurableEquiv d nativeAt).symm
  have integralBound : ENNReal.ofReal |∫ nonroot : MoleculeNonrootConfiguration d old.data, nativeAt nonroot| ≤
      ∫⁻ nonroot : MoleculeNonrootConfiguration d target.data, ENNReal.ofReal (targetAt nonroot) := by
    rw [integralEq, ← Real.enorm_eq_ofReal_abs]
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono_ae
    filter_upwards [compared] with nonroot law
    rw [Real.enorm_eq_ofReal law.1]
    exact ENNReal.ofReal_le_ofReal law.2
  have prefactor : associatedIntegralEpsilonFactor d old.data epsilon =
      associatedIntegralEpsilonFactor d target.data epsilon :=
    (MoleculeDataIso.associatedIntegralEpsilonFactor_eq d iso epsilon).symm
  change ENNReal.ofReal |associatedIntegralEpsilonFactor d old.data epsilon * (∫ nonroot, nativeAt nonroot)| ≤ _
  rw [abs_mul, abs_of_pos (associatedIntegralEpsilonFactor_pos positive),
    ENNReal.ofReal_mul (associatedIntegralEpsilonFactor_pos positive).le, prefactor]
  exact mul_le_mul_right integralBound _

end
end Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorPaperMajorant
