module

public import Boltzmann.HardSphere.Section5Equation561CompleteFiberOrder
public import Boltzmann.HardSphere.Definition514MarkedComponentDecoderNaturality
public import Boltzmann.HardSphere.Definition514AssembledNormalizedSingleRecovery

/-!
# The actual globally ordered single-root orbit map in (5.62)--(5.64)

This is the complete molecule-data map from the encoded single-component
orbit to the actual unnormalized single restriction of the relabeled
ambient assembly. The original unique root label 1 becomes its actual
discarded ambient root r. It is deliberately NOT called a fixed-root (5.15)
relabeling. Its exact global line-order certificate is the combinatorial
input needed for the genuine root-moving Penrose selection argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- Decoding the existing full physical single-component isomorphism gives
the actual finite assembly's literal line embedding. -/
theorem section5Equation561SinglePhysicalIso_ambientLine
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    ∀ (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels)
      (line : (realization.singleRepresentatives
        (reconstructed.discardedRootEquiv root)).1.data.incidence.Line),
      restrictionAmbientLine reconstructed.ambient.molecule.1
        {definition57ExactComponentOfLine reconstructed.ambient.molecule.1 root.1}
        ((definition514Equation561AssembledSingleComponentPhysicalIso realization root
          ).dataIso.incidenceIso.lineEquiv line) =
        definition514Equation561AssembledComponentLineEmbedding realization
          (some (reconstructed.discardedRootEquiv root)) line := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  dsimp only
  intro root line
  apply reconstructed.ambient.molecule.1.labels.injective
  exact ((definition514Equation561AssembledSingleComponentPhysicalIso realization root).label_map line).trans
    (definition514Equation561AssembledComponentLineEmbedding_label realization
      (some (reconstructed.discardedRootEquiv root)) line).symm

/-- The true root-moving complete data isomorphism for the single orbit:
identity on the relabeled intrinsic source data, the actual physical
recovery, then the actual ambient restriction transport. -/
def section5Equation561SingleOrbitDataIso
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      MoleculeDataIso
        (definition514MarkedRelabelByNonrootPermutation
          (definition514Equation561RealizedMarkedComponent realization
            (some (reconstructed.discardedRootEquiv root)))
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstructed permutation).2 (some (reconstructed.discardedRootEquiv root)))).molecule.1.data
        (definition514SingleComponent
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).previousLabels
          ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
            permutation).singleRootEquiv root)).data := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  dsimp only
  intro permutation root
  exact (definition514Equation561AssembledSingleComponentPhysicalIso realization root).dataIso.trans
    ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
      permutation).singleComponentRestrictionIso root).dataIso

private theorem singleRestrictionAmbientLine
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (root : Definition514SingleRoot source.molecule source.previousLabels)
    (line : (definition514SingleComponent source.molecule source.previousLabels root).data.incidence.Line) :
    restrictionAmbientLine target.molecule.1
      {definition57ExactComponentOfLine target.molecule.1 (iso.singleRootEquiv root).1}
      ((iso.singleComponentRestrictionIso root).dataIso.incidenceIso.lineEquiv line) =
    iso.moleculeIso.dataIso.incidenceIso.lineEquiv
      (restrictionAmbientLine source.molecule.1
        {definition57ExactComponentOfLine source.molecule.1 root.1} line) := by
  have natural := iso.componentLineFamilyEquiv_decoder ⟨some root, line⟩
  rw [iso.componentLineFamilyEquiv_some, componentLinesEquiv_some,
    componentLinesEquiv_some] at natural
  exact natural

set_option maxHeartbeats 1000000 in
/-- Exact target label of the actual root-moving single map, read on its
literal assembled ambient line after the actual ambient permutation. -/
theorem section5Equation561SingleOrbitDataIso_label
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels)
      (line : (realization.singleRepresentatives
        (reconstructed.discardedRootEquiv root)).1.data.incidence.Line),
      (definition514SingleComponent
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).previousLabels
        ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
          permutation).singleRootEquiv root)).labels
        ((section5Equation561SingleOrbitDataIso realization permutation root
          ).incidenceIso.lineEquiv line) =
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
        (definition514Equation561AssembledComponentLineEmbedding realization
          (some (reconstructed.discardedRootEquiv root)) line) := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  dsimp only
  intro permutation root line
  let target := definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation
  let ambientIso := definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient permutation
  let physical := definition514Equation561AssembledSingleComponentPhysicalIso realization root
  have natural := singleRestrictionAmbientLine ambientIso root
    (physical.dataIso.incidenceIso.lineEquiv line)
  have reader :
      restrictionAmbientLine target.molecule.1
        {definition57ExactComponentOfLine target.molecule.1 (ambientIso.singleRootEquiv root).1}
        ((section5Equation561SingleOrbitDataIso realization permutation root).incidenceIso.lineEquiv line) =
      definition514Equation561AssembledComponentLineEmbedding realization
        (some (reconstructed.discardedRootEquiv root)) line := by
    exact natural.trans (section5Equation561SinglePhysicalIso_ambientLine realization root line)
  exact congrArg target.molecule.1.labels reader

/-- All line comparisons are preserved and reflected by this particular
root-moving map, including root/nonroot comparisons. No arbitrary data
isomorphism covariance or fixed-root operator claim is used. -/
theorem section5Equation561SingleOrbitDataIso_lt_iff
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels)
      (first second : (ordered.singleRepresentatives
        (reconstructed.discardedRootEquiv root)).1.data.incidence.Line),
      let source := definition514MarkedRelabelByNonrootPermutation
        (definition514Equation561RealizedMarkedComponent ordered
          (some (reconstructed.discardedRootEquiv root)))
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstructed permutation).2 (some (reconstructed.discardedRootEquiv root)))
      let target := definition514SingleComponent
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).previousLabels
        ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
          permutation).singleRootEquiv root)
      let dataIso := section5Equation561SingleOrbitDataIso ordered permutation root
      target.labels (dataIso.incidenceIso.lineEquiv first) <
          target.labels (dataIso.incidenceIso.lineEquiv second) ↔
        source.molecule.1.labels first < source.molecule.1.labels second := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation root first second
  rw [section5Equation561SingleOrbitDataIso_label, section5Equation561SingleOrbitDataIso_label]
  exact section5Equation561ActualSingleRelabeledEmbedding_lt_iff choice realization
    permutation (reconstructed.discardedRootEquiv root) first second

end

end Boltzmann.HardSphere
