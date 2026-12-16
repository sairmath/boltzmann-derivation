module

public import Boltzmann.HardSphere.Section5ActualSingleOrbitIntegrable

/-!
# L1 of the original actual eligible marked class scalar

The input is the normalized coherent cumulant already used by the actual
marked induction step. For each genuine sorted presentation, its `none`
physical label set fills the whole ambient interval. The actual owner has
labels in this same interval, so its residual contains every component.
The existing native contraction and the established whole/none and root
marginal readers then give L1 of every original orbit term. Finite averaging
and the original eligible-class readback retain the literal root set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

private theorem presentation_residual_all
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two) :
    definition514CanonicalResidualComponents
      ((canonicalSourceSplit (actualRealizedPairSplit two presentation.pair)).retainedOwnerMolecule
        presentation.small).1 presentation.markedNone.previousLabels = Finset.univ := by
  let split := actualRealizedPairSplit two presentation.pair
  let owner := (canonicalSourceSplit split).retainedOwnerMolecule presentation.small
  let selected := definition514CanonicalResidualComponents owner.1 presentation.markedNone.previousLabels
  let residual := canonicalComponentRestrictionLabeledMolecule owner.1 selected
  have labels : residual.labels.labelSet =
      Finset.Icc 1 marked.molecule.1.data.incidence.particleLineNumber :=
    presentation.noneIso.labelSet_eq.trans
      (section5ActualOrderedRootNormalizedMolecule_labelSet marked.molecule.1)
  change selected = Finset.univ
  apply Finset.eq_univ_iff_forall.mpr
  intro component
  obtain ⟨root, _, ownerRoot⟩ := owner.2.1.2.2.2.1 component
  have inResidual : owner.1.labels root ∈ residual.labels.labelSet := by
    rw [labels]
    exact markedActualRootedBounds split presentation.small
      (actualRealizedPairSplit_hasPaperRoots two presentation.pair) root
  obtain ⟨localRoot, labelEq⟩ := (residual.labels.mem_labelSet _).mp inResidual
  let original := (componentRestrictionLineNaming owner.1.data owner.1.wellFormed selected).symm localRoot
  have read := componentRestrictionLabeledMolecule_labels_naming owner.1 selected
    (canonicalRestrictionWellFormed owner.1.wellFormed selected) original
  have named : componentRestrictionLineNaming owner.1.data owner.1.wellFormed selected original = localRoot :=
    Equiv.apply_symm_apply _ localRoot
  rw [named] at read
  have same : original.1 = root := owner.1.labels.injective (read.symm.trans labelEq)
  have belongs := (owner.1.data.mem_linesInMoleculeComponents_iff
    owner.1.wellFormed.lineEndWellFormed selected original.1).mp original.2
  change definition57ExactComponentOfLine owner.1 original.1 ∈ selected at belongs
  rw [same, ownerRoot] at belongs
  exact belongs

section WholeToNone

variable {parameters : Definition57Parameters} {N ell s : ℕ} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (previous : H ⊆ ((canonicalSourceSplit split).retainedOwnerMolecule small).1.labels.labelSet)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev wholeMarked := markedActualInputMolecule split small H previous
private abbrev noneMarked := definition514CanonicalRetainedMarkedExactFAtRoot (wholeMarked split small H previous)

private theorem integrable_none_input
    (selected : definition514CanonicalResidualComponents (owner split small).1 H = Finset.univ)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : Integrable (cumulant.coherent.value H)) :
    Integrable (markedActualNativeLocalOperator split small H roots hd positive tau none
      (definition514MarkedEquation542Input d (noneMarked split small H previous) fA
        (cumulant.coherent.value H))) := by
  letI : IsEmpty (Definition514SingleRoot (owner split small) H) :=
    ⟨fun root => root.2.2 (by simp only [selected, Finset.mem_univ])⟩
  let physical : PhysicalLabeledMoleculeIso (owner split small).1
      (definition514ComponentPart (owner split small) H none) := by
    change PhysicalLabeledMoleculeIso (owner split small).1
      (canonicalComponentRestrictionLabeledMolecule (owner split small).1
        (definition514CanonicalResidualComponents (owner split small).1 H))
    rw [selected]
    exact (owner split small).1.canonicalComponentRestrictionAllPhysicalIso
  let density := definition514MarkedEquation542Input d (wholeMarked split small H previous) fA
    (cumulant.coherent.value H)
  have inputL1 : Integrable density :=
    definition514MarkedEquation542Input_integrable (wholeMarked split small H previous) factorL1 previousL1
  have joint := integrable_markedActualNativeRetainedOperator split small roots hd positive tau f0 finite density inputL1
  have preserving := moleculeDataIso_configurationEquiv_measurePreserving physical.dataIso d
  have pulled := preserving.integrable_comp_of_integrable joint
  apply pulled.congr
  have product := preserving.quasiMeasurePreserving.ae
    (ae_markedActualNativeRetainedInput_eq_componentProduct split small roots hd positive tau H previous)
  filter_upwards [product] with initial equal
  have law := equal fA cumulant
  simp only [Fintype.prod_option, Fintype.prod_empty, mul_one] at law
  have read := definition514WholeNoneConfiguration_read (owner split small) H physical initial
  erw [read] at law
  exact law

end WholeToNone

private theorem presented_scalar_integrable
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H : Finset ℕ, Integrable (cumulant.coherent.value H)) :
    Integrable (fun z : Definition514RootLabelConfiguration d Q =>
      associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
          markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
            presentation.small presentation.markedNone.previousLabels
            (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
            (definition514MarkedEquation542Input d presentation.markedNone fA
              (presentation.pullbackCumulant d (cumulant.coherent.value marked.previousLabels)))
            (assembleMoleculeConfiguration
              (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
              ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
                (definition514RootConfigurationOfLabels d marked z), nonroot))) := by
  let split := actualRealizedPairSplit two presentation.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  have inputs : presentation.pullbackCumulant d (cumulant.coherent.value marked.previousLabels) =
      cumulant.coherent.value presentation.markedNone.previousLabels := by
    funext z
    exact (cumulant.coherent.natural presentation.previousLabelEquiv z).symm
  rw [inputs]
  have joint := integrable_none_input split presentation.small presentation.markedNone.previousLabels
    roots presentation.previousSubset (presentation_residual_all presentation) hd positive tau
    f0 finite fA factorL1 cumulant (previousL1 _)
  have marginal := actualNativeRootMarginal_integrable presentation.markedNone.molecule.1.data _ joint
  let rootMap := presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d
  have preserving := ((presentation.noneIso.dataIso.measurePreserving_rootConfigurationMeasurableEquiv d).symm rootMap).comp
    (definition514RootConfigurationOfLabels_measurePreserving marked d)
  exact (preserving.integrable_comp_of_integrable marginal).const_mul _

private theorem representative_integrable
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H : Finset ℕ, Integrable (cumulant.coherent.value H)) :
    Integrable (actualMarkedRepresentativeOrbitScalar marked qualified two hd positive tau fA cumulant.coherent) := by
  by_cases supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0
  · unfold actualMarkedRepresentativeOrbitScalar
    simp only [dite_eq_left supported]
    apply Integrable.div_const
    apply integrable_finsetSum
    intro permutation _
    exact presented_scalar_integrable
      (actualMarkedRepresentativeOrbitPresentation marked qualified two supported permutation)
      hd positive tau f0 finite fA factorL1 cumulant previousL1
  · unfold actualMarkedRepresentativeOrbitScalar
    simp only [dite_eq_right supported]
    exact integrable_zero _ _ _

/-- The original eligible marked scalar is L1 on its literal root phase
measure. Only the same previous input L1 premises and normalized coherent
cumulant used by the actual induction are required. -/
theorem actualEligibleMarkedClassOrbitScalar_integrable
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_})
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H : Finset ℕ, Integrable (cumulant.coherent.value H)) :
    Integrable (actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant.coherent) := by
  obtain ⟨representative, sameClass, qualified⟩ := retained.2.2
  have sameRoots : representative.rootLabels = Q := by
    calc
      representative.rootLabels = definition514AnyRootMarkedExactFClassRootLabels parameters ell
          (definition514AnyRootMarkedExactFClass parameters ell representative) := rfl
      _ = definition514AnyRootMarkedExactFClassRootLabels parameters ell retained.1 :=
        congrArg (definition514AnyRootMarkedExactFClassRootLabels parameters ell) sameClass
      _ = Q := retained.2.1
  rcases representative with ⟨roots, marked⟩
  dsimp only at sameRoots
  subst roots
  apply (representative_integrable marked qualified two hd positive tau f0 finite fA factorL1 cumulant previousL1).congr
  filter_upwards [ae_actualEligibleMarkedClassOrbitScalar_readback retained marked sameClass qualified
    two hd positive tau fA cumulant.coherent] with z equal
  exact equal.symm

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
