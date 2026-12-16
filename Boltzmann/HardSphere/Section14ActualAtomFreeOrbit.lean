module

public import Boltzmann.HardSphere.Section14ActualAtomFreeOperator
public import Boltzmann.HardSphere.Section5ActualSingleOrbitScalar

/-!
# The actual zero-atom tensor row

The exact marked none presentation transports the original one-line
geometry. The native output conull set is pulled back through the genuine
one-particle coordinate isomorphism before the empty nonroot integral is
evaluated. The original epsilon factor is proved to be one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAtomFreeOrbit

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological Section14ActualAtomFreeOperator
open Section14ActualAtomFreeReadback
open scoped BigOperators NNReal

noncomputable section

private theorem single_phase_measurePreserving {d n : ℕ} (one : n = 1) :
    MeasurePreserving (fun phase : PhasePoint d => fun _ : Fin n => phase) := by
  subst n
  exact (volume_preserving_funUnique (Fin 1) (PhasePoint d)).symm
    (MeasurableEquiv.funUnique (Fin 1) (PhasePoint d))

/-- The exact tensor integral of an actual single-line none presentation
has the inverse free readback on the physical one-phase volume. -/
theorem ae_actualAtomFree_presentedTensorRow
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda} (presentation : ActualMarkedScalarPresentation marked two)
    [IsEmpty marked.molecule.1.data.incidence.Atom]
    [Subsingleton marked.molecule.1.data.incidence.Line]
    (root : RootLine marked.molecule.1.data.layers)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    (fun phase : PhasePoint d =>
      associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
          markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
            presentation.small presentation.markedNone.previousLabels
            (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
            (fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line,
              g (initial line.val))
            (assembleMoleculeConfiguration
              (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
              ((fun _ => phase), nonroot))) =ᵐ[volume]
      fun phase => g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) := by
  let M := presentation.markedNone.molecule.1
  let iso := presentation.noneIso.dataIso
  letI : IsEmpty (section5ActualOrderedRootNormalizedMolecule marked.molecule.1).data.incidence.Atom := by
    rw [section5ActualOrderedRootNormalizedMolecule_data]
    infer_instance
  letI : Subsingleton (section5ActualOrderedRootNormalizedMolecule marked.molecule.1).data.incidence.Line := by
    rw [section5ActualOrderedRootNormalizedMolecule_data]
    infer_instance
  let line := iso.incidenceIso.lineEquiv root.1
  letI : IsEmpty M.data.incidence.Atom :=
    ⟨fun atom => isEmptyElim (iso.incidenceIso.atomEquiv.symm atom)⟩
  letI : Subsingleton M.data.incidence.Line :=
    ⟨fun first second => iso.incidenceIso.lineEquiv.symm.injective (Subsingleton.elim _ _)⟩
  have cardinal : Fintype.card M.data.incidence.Line = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨line, fun _ => Subsingleton.elim _ _⟩
  have lineCount : M.data.incidence.lineCount = 1 := by
    simpa only [Identity.card] using cardinal
  have roots (other : M.data.incidence.Line) : M.data.layers.IsRootLine other := by
    rw [Subsingleton.elim other line]
    exact (iso.isRootLine_iff root.1).mpr root.2
  letI : IsEmpty (NonrootLine M.data.layers) := ⟨fun other => other.2 (roots other.1)⟩
  have count : M.data.layers.nonrootLineNumber = 0 := by
    rw [← fintypeCard_nonrootLine]
    exact Fintype.card_eq_zero
  have epsilonOne : associatedIntegralEpsilonFactor d M.data epsilon = 1 := by
    simp only [associatedIntegralEpsilonFactor, associatedIntegralEpsilonExponent,
      count, mul_zero, Nat.cast_zero, neg_zero, zpow_zero]
  have constantPreserving : MeasurePreserving
      (fun phase : PhasePoint d => fun _ : Fin M.data.incidence.lineCount => phase) :=
    single_phase_measurePreserving lineCount
  letI : IsEmpty (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit (actualRealizedPairSplit two presentation.pair)).retainedOwnerMolecule
        presentation.small) presentation.markedNone.previousLabels none).molecule.data.incidence.Atom := by
    change IsEmpty M.data.incidence.Atom
    infer_instance
  letI : Subsingleton (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit (actualRealizedPairSplit two presentation.pair)).retainedOwnerMolecule
        presentation.small) presentation.markedNone.previousLabels none).molecule.data.incidence.Line := by
    change Subsingleton M.data.incidence.Line
    infer_instance
  have native := constantPreserving.quasiMeasurePreserving.ae
    (ae_actualAtomFree_nativeOperator (actualRealizedPairSplit two presentation.pair)
      presentation.small presentation.markedNone.previousLabels
      (actualRealizedPairSplit_hasPaperRoots two presentation.pair) none hd positive tau)
  filter_upwards [native] with phase law
  have assembled (nonroot : MoleculeNonrootConfiguration d M.data) :
      assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.data)
        ((fun _ => phase), nonroot) = fun _ => phase := by
    funext particle
    obtain ⟨other, rfl⟩ := (MoleculeDataIso.canonicalNormalizedLineLabeling M.data).surjective particle
    exact assembleMoleculeConfiguration_root_apply _ (fun _ => phase) nonroot ⟨other, roots other⟩
  have tensorRead (nonroot : MoleculeNonrootConfiguration d M.data) :
      markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
        presentation.small presentation.markedNone.previousLabels
        (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
        (fun initial => ∏ other : M.data.incidence.Line, g (initial other.val))
        (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.data)
          ((fun _ => phase), nonroot)) = g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) := by
    let tensor : Configuration d M.data.incidence.lineCount → ℝ :=
      fun initial => ∏ other : M.data.incidence.Line, g (initial other.val)
    have value : tensor (configurationFreeTransport (-(tau.1 : ℝ)) (fun _ => phase)) =
        g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) := by
      simp only [tensor, configurationFreeTransport, Finset.prod_const, Finset.card_univ,
        cardinal, pow_one]
    exact (congrArg (markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
      presentation.small presentation.markedNone.previousLabels
      (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none tensor)
      (assembled nonroot)).trans ((law tensor).trans value)
  have integrals :
      (∫ nonroot : MoleculeNonrootConfiguration d M.data,
        markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
          presentation.small presentation.markedNone.previousLabels
          (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
          (fun initial => ∏ other : M.data.incidence.Line, g (initial other.val))
          (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.data)
            ((fun _ => phase), nonroot))) =
        ∫ _ : MoleculeNonrootConfiguration d M.data, g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) :=
    integral_congr_ae (Filter.Eventually.of_forall tensorRead)
  have constantIntegral :
      (∫ _ : MoleculeNonrootConfiguration d M.data, g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase)) =
        g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) := by
    rw [Measure.volume_pi_eq_dirac]
    simp only [integral_dirac]
  exact (congrArg₂ (fun factor value : ℝ => factor * value)
    epsilonOne (integrals.trans constantIntegral)).trans (one_mul _)

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

private theorem allMarked_qualified {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514RootDescendsIntoLabels (allMarked M).molecule.1 (allMarked M).previousLabels := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro root _
  apply Or.inr
  refine ⟨root, ?_, Or.inl rfl⟩
  apply (M.1.labels.mem_linesLabeledBy M.1.labels.labelSet root).mpr
  exact (M.1.labels.mem_labelSet _).mpr ⟨root, rfl⟩

/-- Every original permutation slot of an actual atom-free F source is
the same free term, through its original actual none presentation. -/
theorem ae_actualF_atomFree_orbitTensorRow
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (noAtom : ¬ Nonempty M.1.data.incidence.Atom)
    (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g =ᵐ[volume]
      fun phase => g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) := by
  letI : IsEmpty M.1.data.incidence.Atom := ⟨fun atom => noAtom ⟨atom⟩⟩
  letI : Subsingleton M.1.data.incidence.Line := ⟨fun first second =>
    (actualF_atomFree_line_eq_root M noAtom first).trans
      (actualF_atomFree_line_eq_root M noAtom second).symm⟩
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  let presentation := actualMarkedRepresentativeOrbitPresentation (allMarked M)
    (allMarked_qualified M) two supported permutation
  letI : IsEmpty
      (definition514MarkedRelabelByNonrootPermutation
        (definition514QNormalizedMarkedExactFAtRoot (allMarked M)) permutation).molecule.1.data.incidence.Atom := by
    change IsEmpty M.1.data.incidence.Atom
    infer_instance
  letI : Subsingleton
      (definition514MarkedRelabelByNonrootPermutation
        (definition514QNormalizedMarkedExactFAtRoot (allMarked M)) permutation).molecule.1.data.incidence.Line := by
    change Subsingleton M.1.data.incidence.Line
    infer_instance
  have row := ae_actualAtomFree_presentedTensorRow presentation
    ⟨M.1.section14RootLine uniqueRoot, M.1.section14RootLine_isRoot uniqueRoot⟩
    hd positive tau g
  exact row

/-- The complete original orbit average has the free readback. Its
permutation count and original factorial denominator are both proved one. -/
theorem ae_actualF_atomFree_representativeOrbitScalar
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (noAtom : ¬ Nonempty M.1.data.incidence.Atom)
    (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    actualSingleRepresentativeOrbitScalar M two hd positive tau g =ᵐ[volume]
      fun phase => g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) := by
  have roots (line : M.1.data.incidence.Line) : M.1.data.layers.IsRootLine line := by
    rw [actualF_atomFree_line_eq_root M noAtom line]
    exact M.1.section14RootLine_isRoot _
  letI : IsEmpty (NonrootLine M.1.data.layers) := ⟨fun line => line.2 (roots line.1)⟩
  have count : M.1.data.layers.nonrootLineNumber = 0 := by
    rw [← fintypeCard_nonrootLine]
    exact Fintype.card_eq_zero
  have each := ae_all_iff.mpr (fun permutation =>
    ae_actualF_atomFree_orbitTensorRow M noAtom two supported permutation hd positive tau g)
  filter_upwards [each] with phase rows
  rw [actualSingleRepresentativeOrbitScalar_eq_average M two supported hd positive tau g phase]
  simp_rw [rows]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NonrootLinePermutation.card]
  change (M.1.data.layers.nonrootLineNumber.factorial : ℝ) * _ /
    (M.1.data.layers.nonrootLineNumber.factorial : ℝ) = _
  rw [count, Nat.factorial_zero, Nat.cast_one, one_mul, div_one]

/-- The original Definition-5.11 quotient scalar, rather than a replaced
marked class, receives the proved zero-atom free term. -/
theorem ae_actualF_atomFree_classOrbitScalar
    {parameters : Definition57Parameters} {ell : ℕ}
    (cls : Definition511T parameters ell)
    (M : Definition57ExactF parameters ell 1)
    (sameClass : definition511FClass parameters ell 1 M = cls)
    (noAtom : ¬ Nonempty M.1.data.incidence.Atom)
    (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    actualSingleClassOrbitScalar cls two hd positive tau g =ᵐ[volume]
      fun phase => g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) := by
  filter_upwards [ae_actualSingleClassOrbitScalar_readback cls M sameClass two hd positive tau g,
    ae_actualF_atomFree_representativeOrbitScalar M noAtom two supported hd positive tau g]
    with phase read row
  exact read.trans row

end
end Boltzmann.HardSphere.Section14ActualAtomFreeOrbit
