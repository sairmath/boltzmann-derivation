module

public import Boltzmann.HardSphere.Section5ActualEmptyMarkedClass

/-!
# The actual original empty-root scalar equals one

The original empty class is evaluated through its genuine marked `none`
presentation. No particle lines forces every signed weight factor to be
an empty product, and the original geometric fiber is a singleton. The
empty nonroot phase measure has mass one. The complete original orbit and
factorial are retained, and the existing class readback returns to the
unchanged raw cumulant sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open Definition514MarkedExactFAtRootIso
open scoped BigOperators NNReal

noncomputable section

private theorem no_lines {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactFAtRoot parameters ell ∅) : IsEmpty M.1.data.incidence.Line := by
  have bound := definition57ExactFAtRoot_particleLineNumber_le M
  simp only [Finset.card_empty, zero_mul, Nat.le_zero,
    RawIncidence.particleLineNumber_eq_lineCount] at bound
  refine ⟨fun line => ?_⟩
  have range := line.val.isLt
  omega

private theorem no_edges (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Edge :=
  ⟨fun edge => isEmptyElim (M.data.incidence.lineOfEdge edge)⟩

private theorem no_atoms (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Atom := by
  letI := no_edges M
  refine ⟨fun atom => ?_⟩
  have positive : 0 < (M.data.incidence.topPortsAt atom).card := by
    rw [M.wellFormed.atomsHaveTwoTopPorts atom]
    decide
  obtain ⟨port, _⟩ := Finset.card_pos.mp positive
  exact isEmptyElim (M.data.incidence.portEdge port)

private theorem no_clusters (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty (Definition57ExactCluster M) := by
  letI := no_edges M
  refine ⟨fun cluster => ?_⟩
  induction cluster using Quotient.inductionOn with
  | _ edge => exact isEmptyElim edge

private theorem nonroot_zero (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    M.data.layers.nonrootLineNumber = 0 := by
  have empty : M.data.layers.nonrootLines = ∅ := Finset.eq_empty_of_isEmpty _
  simp only [LayerData.nonrootLineNumber, empty, Finset.card_empty]

private theorem previous_empty {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    [IsEmpty marked.molecule.1.data.incidence.Line] : marked.previousLabels = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro label member
  obtain ⟨line, _⟩ := (marked.molecule.1.labels.mem_labelSet label).mp
    (marked.previousLabels_subset member)
  exact isEmptyElim line

private theorem empty_paper {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    [IsEmpty M.molecule.data.incidence.Line]
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (index : Definition57ExactPaperOAtomIndexing M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial *
      definition57PropositionIndicator
        (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau index initial) = 1 := by
  letI := no_atoms M.molecule
  letI := no_clusters M.molecule
  have contacts : paperOrderedContactEvent M boundary hd positive Lambda Gamma tau index initial := by
    refine ⟨{
      interaction := fun atom => isEmptyElim atom
      overlapTime := fun atom => isEmptyElim atom
      actualPrecollision := fun atom => isEmptyElim atom }, ?_⟩
    intro atom
    exact isEmptyElim atom
  rw [(definition57PropositionIndicator_eq_one_iff _).mpr contacts]
  simp only [clusterSupportIndicator, Fintype.prod_empty, mul_one]

section ActualEmptySlot

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (part : Option (Definition514SingleRoot ((canonicalSourceSplit split).retainedOwnerMolecule small) H))

private abbrev localM := definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit split).retainedOwnerMolecule small) H part

variable [IsEmpty (localM split small H part).molecule.data.incidence.Line]

include roots in
private theorem empty_allowed {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    markedActualAllowedMultiplier (canonicalSourceSplit split) small H hd positive tau initial part = 1 := by
  let base := markedActualCBase (canonicalSourceSplit split) small H part
  letI : IsEmpty base.data.incidence.Line := ⟨fun line => by
    have member : base.labels line ∈ (localM split small H part).molecule.labels.labelSet := by
      rw [markedActualComponentLabelSet_eq_base split small H roots part]
      exact (base.labels.mem_labelSet _).mpr ⟨line, rfl⟩
    obtain ⟨source, _⟩ := ((localM split small H part).molecule.labels.mem_labelSet _).mp member
    exact isEmptyElim source⟩
  letI := no_edges base
  letI : IsEmpty (Definition510LabeledPossibleOverlap base) :=
    ⟨fun overlap => isEmptyElim overlap.1.1.1⟩
  have empty : markedActualAllowedPrime (canonicalSourceSplit split) small H part = ∅ :=
    Finset.eq_empty_of_isEmpty _
  simp only [markedActualAllowedMultiplier, empty, Finset.prod_empty]

private theorem empty_weight {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount) :
    markedActualNativeLocalWeight split small H roots hd positive tau part initial = 1 := by
  let M := localM split small H part
  letI := no_atoms M.molecule
  have sign : overlapAtomSign M.molecule.data = 1 := by
    have cOnly : M.molecule.data.IsCMolecule := fun atom => isEmptyElim atom
    rw [overlapAtomSign, cOnly.overlapAtomNumber_eq_zero, pow_zero]
  unfold markedActualNativeLocalWeight markedActualComponentLocalWeight
  rw [sign, empty_paper, empty_allowed split small H roots part hd positive tau.1]
  norm_num

private theorem empty_operator {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (density : Configuration d (localM split small H part).molecule.data.incidence.lineCount → ℝ)
    (one : ∀ initial, density initial = 1)
    (output : Configuration d (localM split small H part).molecule.data.incidence.lineCount) :
    markedActualNativeLocalOperator split small H roots hd positive tau part density output = 1 := by
  letI : IsEmpty (Fin (localM split small H part).molecule.data.incidence.lineCount) :=
    ⟨fun particle => isEmptyElim
      (Identity.equivFin.symm particle : (localM split small H part).molecule.data.incidence.Line)⟩
  have flow : (fun initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount =>
      geometricTrajectory (markedActualDeletion split small H roots part) Identity.equivFin hd positive tau initial tau.1) =
      id := funext (fun _ => Subsingleton.elim _ _)
  change phaseFiberSumReal
    (fun initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount =>
      geometricTrajectory (markedActualDeletion split small H roots part) Identity.equivFin
        hd positive tau initial tau.1)
    (fun initial => markedActualNativeLocalWeight split small H roots hd positive tau part initial *
      density initial) output = 1
  rw [flow, phaseFiberSumReal_id, empty_weight split small H roots part hd positive tau, one, mul_one]

end ActualEmptySlot

private theorem presented_one {parameters : Definition57Parameters} {ell : ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell ∅} {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d ∅) :
    associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
      (∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
        markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
          presentation.small presentation.markedNone.previousLabels
          (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
          (definition514MarkedEquation542Input d presentation.markedNone fA
            (presentation.pullbackCumulant d (cumulant.coherent.value marked.previousLabels)))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
            ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
              (definition514RootConfigurationOfLabels d marked z), nonroot))) = 1 := by
  letI := no_lines marked.molecule
  letI : IsEmpty presentation.markedNone.molecule.1.data.incidence.Line :=
    ⟨fun line => (no_lines marked.molecule).false
      (presentation.noneIso.dataIso.incidenceIso.lineEquiv.symm line)⟩
  have previousOne : ∀ config : Definition514MarkedLabelConfiguration d marked,
      cumulant.coherent.value marked.previousLabels config = 1 := by
    change ∀ config : {label : ℕ // label ∈ marked.previousLabels} → PhasePoint d,
      cumulant.coherent.value marked.previousLabels config = 1
    rw [previous_empty marked]
    exact cumulant.empty_eq_one
  have inputOne (initial : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount) :
      definition514MarkedEquation542Input d presentation.markedNone fA
        (presentation.pullbackCumulant d (cumulant.coherent.value marked.previousLabels)) initial = 1 := by
    unfold definition514MarkedEquation542Input
    rw [Fintype.prod_empty, one_mul]
    exact previousOne _
  letI : IsEmpty
      (localM (actualRealizedPairSplit two presentation.pair) presentation.small
        presentation.markedNone.previousLabels none).molecule.data.incidence.Line :=
    (inferInstance : IsEmpty presentation.markedNone.molecule.1.data.incidence.Line)
  have operatorOne (output : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount) :
      markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
        presentation.small presentation.markedNone.previousLabels
        (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
        (definition514MarkedEquation542Input d presentation.markedNone fA
          (presentation.pullbackCumulant d (cumulant.coherent.value marked.previousLabels))) output = 1 :=
    empty_operator (actualRealizedPairSplit two presentation.pair) presentation.small
      presentation.markedNone.previousLabels (actualRealizedPairSplit_hasPaperRoots two presentation.pair)
      none hd positive tau _ inputOne output
  simp_rw [operatorOne]
  have epsilonOne : associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon = 1 := by
    simp only [associatedIntegralEpsilonFactor, associatedIntegralEpsilonExponent,
      nonroot_zero presentation.markedNone.molecule.1, mul_zero, Nat.cast_zero, neg_zero, zpow_zero]
  rw [epsilonOne, one_mul, Measure.volume_pi_eq_dirac]
  simp

private theorem representative_one {parameters : Definition57Parameters} {ell : ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell ∅)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d ∅) :
    actualMarkedRepresentativeOrbitScalar marked qualified two hd positive tau fA cumulant.coherent z = 1 := by
  letI := no_lines marked.molecule
  have count := nonroot_zero marked.molecule.1
  unfold actualMarkedRepresentativeOrbitScalar
  rw [dite_eq_left supported]
  have rows (permutation : NonrootLinePermutation (definition514QNormalizedMarkedExactFAtRoot marked).molecule.1) :=
    presented_one (actualMarkedRepresentativeOrbitPresentation marked qualified two supported permutation)
      hd positive tau fA cumulant z
  have numerator : (∑ permutation : NonrootLinePermutation
        (definition514QNormalizedMarkedExactFAtRoot marked).molecule.1,
      (1 : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      NonrootLinePermutation.card]
    change (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) = 1
    rw [count, Nat.factorial_zero, Nat.cast_one]
  calc
    _ = (∑ permutation : NonrootLinePermutation
        (definition514QNormalizedMarkedExactFAtRoot marked).molecule.1, (1 : ℝ)) /
        (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro permutation _
      exact rows permutation
    _ = 1 := by rw [numerator, count, Nat.factorial_zero, Nat.cast_one, div_one]

/-- The unchanged original raw cumulant at empty roots is one AE. Its sole
class is the actual empty molecule; every original orbit term and native
integral has been evaluated, using only the previous empty normalization. -/
theorem ae_actualNextLayerRawCumulant_empty_eq_one
    (parameters : Definition57Parameters) {ell : ℕ} (ellPositive : 1 ≤ ell)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d ∅ ∂volume,
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant ∅ z = 1 := by
  let marked := actualEmptyMarkedRepresentative parameters ellPositive two
  letI := no_lines marked.molecule
  have qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels :=
    ⟨marked.previousLabels_subset, fun line => isEmptyElim line⟩
  have supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0 :=
    ⟨(emptyCComplement_conditions ellPositive ∅ parameters two).2.2.1,
      (emptyCComplement_conditions ellPositive ∅ parameters two).2.2.2.1⟩
  filter_upwards [ae_actualEligibleMarkedClassOrbitScalar_readback
    (actualEmptyEligibleMarkedClass parameters ellPositive two) marked rfl qualified
    two hd positive tau fA cumulant.coherent] with z equal
  rw [actualNextLayerRawCumulant_empty_eq_class parameters ellPositive two hd positive tau fA cumulant z,
    equal]
  exact representative_one marked qualified supported two hd positive tau fA cumulant z

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
