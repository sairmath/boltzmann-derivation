module

public import Boltzmann.HardSphere.Section5ActualMarkedAnchorAssembly
public import Boltzmann.HardSphere.Section5ActualRetainedOrbitRow
public import Boltzmann.HardSphere.Section5RetainedNativeOperatorIso

/-!
# Original anchor products through actual physical retained operators

Reuse the complete original retained operator covariance. The two actual
equation-(5.60) decompositions then compare component products, with input
L1 supplying each section's legitimate factorization. No component product
identity or output integrability is a hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

private theorem configuration_trans {a b c : MoleculeData}
    (left : MoleculeDataIso a b) (right : MoleculeDataIso b c) (d : ℕ) :
    (left.trans right).configurationEquiv d =
      (right.configurationEquiv d).trans (left.configurationEquiv d) := by
  apply Equiv.ext
  intro initial
  funext index
  change initial (right.incidenceIso.lineEquiv
      (left.incidenceIso.lineEquiv (Identity.equivFin.symm index))).val =
    initial (right.incidenceIso.lineEquiv
      (Identity.equivFin.symm (left.incidenceIso.lineEquiv (Identity.equivFin.symm index)).val)).val
  exact (congrArg (fun line => initial (right.incidenceIso.lineEquiv line).val)
    (Identity.equivFin.symm_apply_apply (left.incidenceIso.lineEquiv (Identity.equivFin.symm index)))).symm

private theorem configuration_symm {a b : MoleculeData} (iso : MoleculeDataIso a b) (d : ℕ) :
    iso.symm.configurationEquiv d = (iso.configurationEquiv d).symm := by
  apply Equiv.ext
  intro initial
  rfl

private theorem native_input_square {a b c e : MoleculeData}
    (left : MoleculeDataIso a b) (middle : MoleculeDataIso b c) (right : MoleculeDataIso e c)
    (d : ℕ) (initial : Configuration d e.incidence.lineCount) :
    (left.configurationEquiv d).symm
        (((left.trans middle).trans right.symm).configurationEquiv d initial) =
      middle.configurationEquiv d ((right.configurationEquiv d).symm initial) := by
  rw [configuration_trans, configuration_trans, configuration_symm]
  simp only [Equiv.trans_apply]
  exact (left.configurationEquiv d).symm_apply_apply _

private theorem pull_paper_roots {d s : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    {P : MoleculeRootConfiguration d M.data → Prop} (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume, P (remark513PaperConfigurationToMoleculeRoot M s roots
      ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  let index := (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)
  have pulled := (volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d)
    index.symm).quasiMeasurePreserving.ae good
  filter_upwards [pulled] with head law
  have read : MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm head =
      remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  exact read ▸ law

section OneSplit

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private def ownerIso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule
    (owner split small).1 :=
  (canonicalSourceSplit split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)
private abbrev ownerRoots := definition57ExactFAtRoot_rootLabelSet_eq (owner split small)
private abbrev originalRoots := (ownerIso split small roots).rootLabelSet_eq.symm.trans (ownerRoots split small)

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def originalOperator
    (density : Configuration d (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount → ℝ) :=
  phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split)
    Identity.equivFin hd positive tau initial tau.1)
    (fun initial => retainedNativePenroseWeight hd positive tau split small initial * density initial)

private def originalIntegral
    (density : Configuration d (owner split small).1.data.incidence.lineCount → ℝ)
    (head : Configuration d s) : ℝ :=
  associatedIntegralEpsilonFactor d (retainedCanonicalOneLayer split).molecule.data epsilon *
    ∫ nonroot, originalOperator split small hd positive tau
      (fun initial => density (((ownerIso split small roots).dataIso.configurationEquiv d).symm initial))
      (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot (retainedCanonicalOneLayer split).molecule s
          (originalRoots split small roots) ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

private def ownerIntegral
    (density : Configuration d (owner split small).1.data.incidence.lineCount → ℝ)
    (head : Configuration d s) : ℝ :=
  associatedIntegralEpsilonFactor d (owner split small).1.data epsilon *
    ∫ nonroot, markedActualNativeRetainedOperator split small roots hd positive tau density
      (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot (owner split small).1 s (ownerRoots split small)
          ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

private theorem ae_originalIntegral_owner
    (density : Configuration d (owner split small).1.data.incidence.lineCount → ℝ) :
    ∀ᵐ head : Configuration d s ∂volume,
      originalIntegral split small roots hd positive tau density head =
        ownerIntegral split small roots hd positive tau density head := by
  have law := ae_actualPaperNonrootIntegral_physical (ownerIso split small roots)
    (originalRoots split small roots) (ownerRoots split small)
    (originalOperator split small hd positive tau
      (fun initial => density (((ownerIso split small roots).dataIso.configurationEquiv d).symm initial)))
    (markedActualNativeRetainedOperator split small roots hd positive tau density)
    (Filter.Eventually.of_forall (fun _ => rfl))
  filter_upwards [law] with head equal
  exact congrArg₂ (fun a b : ℝ => a * b)
    ((ownerIso split small roots).dataIso.associatedIntegralEpsilonFactor_eq d epsilon).symm equal

variable (H : Finset ℕ) (previous : H ⊆ (owner split small).1.labels.labelSet)

private abbrev marked := markedActualInputMolecule split small H previous

private def componentProduct
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ :=
  let componentRoots := (definition514RootConfigurationMeasurableEquiv (owner split small) H d).symm
    (remark513PaperConfigurationToMoleculeRoot (owner split small).1 s (ownerRoots split small)
      ((paperConfigurationMeasurableEquiv d s).symm head))
  (associatedIntegralEpsilonFactor d
      (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small H previous)).molecule.1.data epsilon *
    ∫ nonroot, markedActualNativeLocalOperator split small H roots hd positive tau none
      (definition514CanonicalMarkedComponentEquation542Input d (marked split small H previous) fA cumulant none)
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small H previous)).molecule.1.data)
        (componentRoots.1, nonroot))) *
  ∏ single : Definition514SingleRoot (owner split small) H,
    associatedIntegralEpsilonFactor d
      (definition514CanonicalSingleEmptyMarkedComponent (marked split small H previous) single).molecule.1.data epsilon *
      ∫ nonroot, markedActualNativeLocalOperator split small H roots hd positive tau (some single)
        (definition514CanonicalMarkedComponentEquation542Input d (marked split small H previous) fA cumulant (some single))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            (definition514CanonicalSingleEmptyMarkedComponent (marked split small H previous) single).molecule.1.data)
          (componentRoots.2 single, nonroot))

private theorem ae_originalIntegral_product
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : Integrable (cumulant.coherent.value H)) :
    ∀ᵐ head : Configuration d s ∂volume,
      originalIntegral split small roots hd positive tau
          (definition514MarkedEquation542Input d (marked split small H previous) fA (cumulant.coherent.value H)) head =
        componentProduct split small roots hd positive tau H previous fA cumulant head := by
  have inputs := definition514MarkedEquation542Input_integrable (marked split small H previous) factorL1 previousL1
  have factorization := pull_paper_roots (owner split small).1 (ownerRoots split small)
    (ae_markedActualEquation560_epsilonIntegral_factorization split small H roots hd positive tau previous
      f0 finite fA cumulant inputs)
  have native := ae_originalIntegral_owner split small roots hd positive tau
    (definition514MarkedEquation542Input d (marked split small H previous) fA (cumulant.coherent.value H))
  filter_upwards [native, factorization] with head first second
  exact first.trans second.2

end OneSplit

section PhysicalProducts

variable {d N K ell s : ℕ} {parameters : Definition57Parameters} {firstFits : s ≤ N} {secondFits : s ≤ K}
  (first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters firstFits)
  (second : Definition510Equation525526PhysicalSplitBoundary K ell s parameters secondFits)
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) firstFits).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) secondFits).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)
  (firstRoots : Definition510Equation525PhysicalSourceHasPaperRoots first.source)
  (secondRoots : Definition510Equation525PhysicalSourceHasPaperRoots second.source)
  (firstH secondH : Finset ℕ)
  (firstPrevious : firstH ⊆ (owner first firstSmall).1.labels.labelSet)
  (secondPrevious : secondH ⊆ (owner second secondSmall).1.labels.labelSet)
  (physical : PhysicalLabeledMoleculeIso (owner first firstSmall).1 (owner second secondSmall).1)
  (marking : ∀ line, (owner second secondSmall).1.labels (physical.dataIso.incidenceIso.lineEquiv line) ∈ secondH ↔
    (owner first firstSmall).1.labels line ∈ firstH)

private def ownerOrderIso : Definition514MarkedOrderPreservingIso
    (marked first firstSmall firstH firstPrevious) (marked second secondSmall secondH secondPrevious) where
  markedIso := { moleculeIso := physical.toLabeledMoleculeIso, previous_mem_map := marking }
  order_within_component a b _ less := by
    change (owner second secondSmall).1.labels (physical.dataIso.incidenceIso.lineEquiv b) <
      (owner second secondSmall).1.labels (physical.dataIso.incidenceIso.lineEquiv a)
    rw [physical.label_map, physical.label_map]
    exact less

include physical marking in
private theorem ae_componentProduct_physical
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (firstL1 : Integrable (cumulant.coherent.value firstH))
    (secondL1 : Integrable (cumulant.coherent.value secondH)) :
    ∀ᵐ head : Configuration d s ∂volume,
      componentProduct first firstSmall firstRoots hd positive tau firstH firstPrevious fA cumulant head =
        componentProduct second secondSmall secondRoots hd positive tau secondH secondPrevious fA cumulant head := by
  let firstInput := definition514MarkedEquation542Input d (marked first firstSmall firstH firstPrevious)
    fA (cumulant.coherent.value firstH)
  let secondInput := definition514MarkedEquation542Input d (marked second secondSmall secondH secondPrevious)
    fA (cumulant.coherent.value secondH)
  let firstIso := ownerIso first firstSmall firstRoots
  let secondIso := ownerIso second secondSmall secondRoots
  let originalIso := (firstIso.trans physical).trans secondIso.symm
  let sourceInput := fun initial => firstInput ((firstIso.dataIso.configurationEquiv d).symm initial)
  let targetInput := fun initial => secondInput ((secondIso.dataIso.configurationEquiv d).symm initial)
  have ownerInputs (initial) : secondInput initial = firstInput (physical.dataIso.configurationEquiv d initial) := by
    let order := ownerOrderIso first second firstSmall secondSmall firstH secondH firstPrevious secondPrevious physical marking
    have law := order.markedEquation542Input_natural d fA (cumulant.coherent.value firstH) initial
    have cumulantRead : cumulant.coherent.value secondH =
        order.pullbackCumulant d (cumulant.coherent.value firstH) :=
      cumulant.coherent.value_eq_pullback order
    rw [← cumulantRead] at law
    exact law
  have inputs : (fun initial => sourceInput (originalIso.dataIso.configurationEquiv d initial)) = targetInput := by
    funext initial
    change firstInput ((firstIso.dataIso.configurationEquiv d).symm
      (((firstIso.dataIso.trans physical.dataIso).trans secondIso.dataIso.symm).configurationEquiv d initial)) = _
    rw [native_input_square]
    exact (ownerInputs _).symm
  have operators : (fun output => originalOperator first firstSmall hd positive tau sourceInput
      (originalIso.dataIso.configurationEquiv d output)) =ᵐ[volume]
        originalOperator second secondSmall hd positive tau targetInput := by
    have natural := ae_retainedNativeOperator_physical originalIso firstSmall secondSmall hd positive tau
    filter_upwards [natural] with output equal
    have law := equal sourceInput
    change originalOperator first firstSmall hd positive tau sourceInput
        (originalIso.dataIso.configurationEquiv d output) =
      originalOperator second secondSmall hd positive tau
        (fun initial => sourceInput (originalIso.dataIso.configurationEquiv d initial)) output at law
    rw [inputs] at law
    exact law
  have integrals := ae_actualPaperNonrootIntegral_physical originalIso
    (originalRoots first firstSmall firstRoots) (originalRoots second secondSmall secondRoots) _ _ operators
  have firstProduct := ae_originalIntegral_product first firstSmall firstRoots hd positive tau firstH firstPrevious
    f0 finite fA factorL1 cumulant firstL1
  have secondProduct := ae_originalIntegral_product second secondSmall secondRoots hd positive tau secondH secondPrevious
    f0 finite fA factorL1 cumulant secondL1
  filter_upwards [integrals, firstProduct, secondProduct] with head equal left right
  exact left.symm.trans ((congrArg₂ (fun a b : ℝ => a * b)
    (originalIso.dataIso.associatedIntegralEpsilonFactor_eq d epsilon).symm equal).trans right)

end PhysicalProducts

section OriginalAnchor

private abbrev Anchor {parameters : Definition57Parameters} {ell s : ℕ}
    (cls : Definition511F parameters ell s) :=
  Definition537PhysicalRegularTailPlacementAnchor cls
    (definition537PhysicalRegularNormalizedAdmissibleTailSubset
      (definition537Definition511FParticleCount cls - s) cls le_rfl)

variable {parameters : Definition57Parameters} {ell s : ℕ}
  (cls : Definition511F parameters ell s) (anchor : Anchor cls)
  (H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset})

private abbrev realization := actualRegularAnchorIndependentRealization cls anchor H
private abbrev ordered := definition514Equation561OrderPreservingIndependentRHSRealization
  (realization cls anchor H)
private abbrev assembly := definition514Equation561ActualPermutationRobustReconstruction
  (ordered cls anchor H)
private abbrev Supported := (assembly cls anchor H).ambient.molecule.1.data.IsFull ∧
  (assembly cls anchor H).ambient.molecule.1.data.incidence.linkCount = 0
private abbrev assemblyOrbit (permutation : NonrootLinePermutation (assembly cls anchor H).ambient.molecule.1) :=
  definition514MarkedRelabelByNonrootPermutation (assembly cls anchor H).ambient permutation

variable (two : 2 ≤ parameters.Lambda)

private abbrev orbitBase (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  regularAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FParticleCount cls - s) le_rfl
private abbrev orbitPair (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  fullRegularRetainedPair (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (orbitBase cls anchor full permutation)
private abbrev orbitSplit (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit two (orbitPair cls anchor two full permutation)
private abbrev orbitSmall (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  fullRegularRetainedPair_regular
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (orbitBase cls anchor full permutation)
private abbrev orbitRoots (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit_hasPaperRoots two (orbitPair cls anchor two full permutation)
private abbrev anchorOrbit (permutation : NonrootLinePermutation anchor.representative.1) :=
  definition514MarkedRelabelByNonrootPermutation (actualRegularAnchorMarked cls anchor H) permutation

private def anchorOwnerPhysical (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    PhysicalLabeledMoleculeIso (anchorOrbit cls anchor H permutation).molecule.1
      (owner (orbitSplit cls anchor two full permutation) (orbitSmall cls anchor two full permutation)).1 :=
  (Classical.choice (regularAnchorFullSectorClass_native cls le_rfl anchor full permutation
    (definition537Definition511FParticleCount cls - s) le_rfl two).1).symm.trans
    (ownerIso (orbitSplit cls anchor two full permutation) (orbitSmall cls anchor two full permutation)
      (orbitRoots cls anchor two full permutation))

private theorem anchorPrevious (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    (anchorOrbit cls anchor H permutation).previousLabels ⊆
      (owner (orbitSplit cls anchor two full permutation) (orbitSmall cls anchor two full permutation)).1.labels.labelSet := by
  rw [(anchorOwnerPhysical cls anchor H two full permutation).labelSet_eq]
  exact (anchorOrbit cls anchor H permutation).previousLabels_subset

variable (permutation : NonrootLinePermutation (assembly cls anchor H).ambient.molecule.1)
  (row : ActualRetainedAllocatedOrbitRow (realization cls anchor H) permutation two)

private abbrev rowSplit := actualRealizedPairSplit two row.pair
private abbrev rowRoots := actualRealizedPairSplit_hasPaperRoots two row.pair
private theorem rowPrevious : (assemblyOrbit cls anchor H permutation).previousLabels ⊆
    (owner (rowSplit cls anchor H two permutation row) row.small).1.labels.labelSet := by
  rw [row.wholeIso.labelSet_eq]
  exact (assemblyOrbit cls anchor H permutation).previousLabels_subset

private abbrev targetPermutation := actualRegularAnchorAssemblyOrbitEquiv cls anchor H permutation

private def actualOwnersPhysical (full : anchor.representative.1.data.IsFull) :
    PhysicalLabeledMoleculeIso
      (owner (rowSplit cls anchor H two permutation row) row.small).1
      (owner (orbitSplit cls anchor two full (targetPermutation cls anchor H permutation))
        (orbitSmall cls anchor two full (targetPermutation cls anchor H permutation))).1 :=
  row.wholeIso.symm.trans (actualRegularAnchorAssemblyOrbitPhysical cls anchor H two full permutation)

private theorem actualOwners_marking (full : anchor.representative.1.data.IsFull)
    (line : (owner (rowSplit cls anchor H two permutation row) row.small).1.data.incidence.Line) :
    (owner (orbitSplit cls anchor two full (targetPermutation cls anchor H permutation))
        (orbitSmall cls anchor two full (targetPermutation cls anchor H permutation))).1.labels
      ((actualOwnersPhysical cls anchor H two permutation row full).dataIso.incidenceIso.lineEquiv line) ∈
        (anchorOrbit cls anchor H (targetPermutation cls anchor H permutation)).previousLabels ↔
      (owner (rowSplit cls anchor H two permutation row) row.small).1.labels line ∈
        (assemblyOrbit cls anchor H permutation).previousLabels := by
  let source := row.wholeIso.dataIso.incidenceIso.lineEquiv.symm line
  have marks := (actualRegularAnchorAssemblyOrbitMarkedIso cls anchor H two full permutation).previous_mem_map source
  have labels := row.wholeIso.label_map source
  have cancel := row.wholeIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply line
  change (owner (rowSplit cls anchor H two permutation row) row.small).1.labels
    (row.wholeIso.dataIso.incidenceIso.lineEquiv source) = _ at labels
  rw [show row.wholeIso.dataIso.incidenceIso.lineEquiv source = line from cancel] at labels
  change (owner (orbitSplit cls anchor two full (targetPermutation cls anchor H permutation))
        (orbitSmall cls anchor two full (targetPermutation cls anchor H permutation))).1.labels
      ((actualRegularAnchorAssemblyOrbitMarkedIso cls anchor H two full permutation).moleculeIso.dataIso.incidenceIso.lineEquiv source) ∈
        (anchorOrbit cls anchor H (targetPermutation cls anchor H permutation)).previousLabels ↔
      (owner (rowSplit cls anchor H two permutation row) row.small).1.labels line ∈
        (assemblyOrbit cls anchor H permutation).previousLabels
  rw [labels]
  exact marks

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def assemblyProduct (fA : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) (head : Configuration d s) : ℝ :=
  componentProduct (rowSplit cls anchor H two permutation row) row.small
    (rowRoots cls anchor H two permutation row) hd positive tau
    (assemblyOrbit cls anchor H permutation).previousLabels
    (rowPrevious cls anchor H two permutation row) fA cumulant head

private def anchorProduct (full : anchor.representative.1.data.IsFull)
    (originalPermutation : NonrootLinePermutation anchor.representative.1)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ :=
  componentProduct (orbitSplit cls anchor two full originalPermutation)
    (orbitSmall cls anchor two full originalPermutation) (orbitRoots cls anchor two full originalPermutation)
    hd positive tau (anchorOrbit cls anchor H originalPermutation).previousLabels
    (anchorPrevious cls anchor H two full originalPermutation) fA cumulant head

private theorem ae_assemblyProduct_anchor
    (full : anchor.representative.1.data.IsFull)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ previous, Integrable (cumulant.coherent.value previous)) :
    ∀ᵐ head : Configuration d s ∂volume,
      assemblyProduct cls anchor H two permutation row hd positive tau fA cumulant head =
        anchorProduct cls anchor H two hd positive tau full
          (targetPermutation cls anchor H permutation) fA cumulant head := by
  exact ae_componentProduct_physical
    (rowSplit cls anchor H two permutation row)
    (orbitSplit cls anchor two full (targetPermutation cls anchor H permutation)) row.small
    (orbitSmall cls anchor two full (targetPermutation cls anchor H permutation))
    (rowRoots cls anchor H two permutation row)
    (orbitRoots cls anchor two full (targetPermutation cls anchor H permutation))
    (assemblyOrbit cls anchor H permutation).previousLabels
    (anchorOrbit cls anchor H (targetPermutation cls anchor H permutation)).previousLabels
    (rowPrevious cls anchor H two permutation row)
    (anchorPrevious cls anchor H two full (targetPermutation cls anchor H permutation))
    (actualOwnersPhysical cls anchor H two permutation row full)
    (actualOwners_marking cls anchor H two permutation row full)
    hd positive tau f0 finite fA factorL1 cumulant (previousL1 _) (previousL1 _)

/-- The complete assembled orbit of genuine actual equation-(5.60) products.
The original full/no-link support branch and the ambient inverse factorial
are retained. Every summand is an actual split supplied by regular coverage. -/
def actualRegularAnchorAssemblyProductAverage
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ :=
  if supported : Supported cls anchor H then
    definition48InverseFactorialReal (assembly cls anchor H).ambient.molecule.1.data.layers.nonrootLineNumber *
      ∑ permutation : NonrootLinePermutation (assembly cls anchor H).ambient.molecule.1,
        assemblyProduct cls anchor H two permutation
          (actualRetainedAllocatedOrbitRow (realization cls anchor H) permutation two supported.1 supported.2)
          hd positive tau fA cumulant head
  else 0

private theorem anchor_average_read (full : anchor.representative.1.data.IsFull)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (head : Configuration d s) :
    actualRegularAnchorMarkedOrbitProducts two hd positive tau cls anchor full H fA cumulant head =
      definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
        ∑ originalPermutation : NonrootLinePermutation anchor.representative.1,
          anchorProduct cls anchor H two hd positive tau full originalPermutation fA cumulant head := rfl

/-- The original fixed-mark class orbit is the actual assembled product
orbit at the SAME original paper root, almost everywhere. This uses input
L1 and the proved whole signed operator covariance, with no product-identity
or output-L1 premise. The full and nonfull branches are both included. -/
theorem ae_actualRegularAnchorMarkedOrbitProducts_eq_assembly
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ previous, Integrable (cumulant.coherent.value previous)) :
    ∀ᵐ head : Configuration d s ∂volume,
      (if full : anchor.representative.1.data.IsFull then
        actualRegularAnchorMarkedOrbitProducts two hd positive tau cls anchor full H fA cumulant head
      else 0) = actualRegularAnchorAssemblyProductAverage cls anchor H two hd positive tau fA cumulant head := by
  by_cases supported : Supported cls anchor H
  · have full := (actualRegularAnchorAssembly_supported_iff cls anchor H).mp supported
    have each := ae_all_iff.mpr (fun permutation : NonrootLinePermutation (assembly cls anchor H).ambient.molecule.1 =>
      ae_assemblyProduct_anchor cls anchor H two permutation
        (actualRetainedAllocatedOrbitRow (realization cls anchor H) permutation two supported.1 supported.2)
        hd positive tau full f0 finite fA factorL1 cumulant previousL1)
    filter_upwards [each] with head equal
    rw [dite_eq_left full, anchor_average_read, actualRegularAnchorAssemblyProductAverage, dite_eq_left supported,
      actualRegularAnchorAssembly_nonrootCount]
    apply congrArg (fun value : ℝ =>
      definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) * value)
    rw [← (actualRegularAnchorAssemblyOrbitEquiv cls anchor H).sum_comp
      (fun originalPermutation => anchorProduct cls anchor H two hd positive tau full originalPermutation fA cumulant head)]
    apply Finset.sum_congr rfl
    intro permutation _
    exact (equal permutation).symm
  · have notFull : ¬ anchor.representative.1.data.IsFull := fun full =>
      supported ((actualRegularAnchorAssembly_supported_iff cls anchor H).mpr full)
    filter_upwards [] with head
    rw [dite_eq_right notFull, actualRegularAnchorAssemblyProductAverage, dite_eq_right supported]

end OriginalAnchor

section OriginalClass

variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (cls : Definition511F parameters ell s)

/-- The original regular class product sum consumes all of the actual
assembled marked orbits. The absent-anchor and nonfull branches of the
original class term are preserved, as are all marks and permutations. -/
theorem ae_actualRegularClassMarkedProducts_eq_assemblySum
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ previous, Integrable (cumulant.coherent.value previous)) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head =
        if present : Nonempty (Anchor cls) then
          let anchor := Classical.choice present
          ∑ H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset},
            actualRegularAnchorAssemblyProductAverage cls anchor H two hd positive tau fA cumulant head
        else 0 := by
  by_cases present : Nonempty (Anchor cls)
  · let anchor := Classical.choice present
    have each := ae_all_iff.mpr (fun H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset} =>
      ae_actualRegularAnchorMarkedOrbitProducts_eq_assembly cls anchor H two hd positive tau
        f0 finite fA factorL1 cumulant previousL1)
    filter_upwards [each] with head equal
    rw [actualRegularClassMarkedProducts_eq_markedOrbitSum, dite_eq_left present, dite_eq_left present]
    by_cases full : anchor.representative.1.data.IsFull
    · rw [dite_eq_left full]
      apply Finset.sum_congr rfl
      intro H _
      exact (dite_eq_left full).symm.trans (equal H)
    · rw [dite_eq_right full]
      exact (Finset.sum_eq_zero (fun H _ => (dite_eq_right full).symm.trans (equal H) |>.symm)).symm
  · filter_upwards [] with head
    rw [actualRegularClassMarkedProducts_eq_markedOrbitSum, dite_eq_right present, dite_eq_right present]

end OriginalClass

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
