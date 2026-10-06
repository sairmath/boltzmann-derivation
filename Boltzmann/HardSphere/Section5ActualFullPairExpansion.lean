module

public import Boltzmann.HardSphere.Section5OriginalPaperRootCarrier
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526PaperRootRealizedRange

/-!
# Actual equation-(5.26) expansion on the free-ended realized pair carrier

The actual split preserves and reflects free ends. Restrict the existing
paper-root range equivalence by this intrinsic condition, then transport
the proved complete actual operator expansion with coefficient one.
As in (5.26), the term is still the COMPLETE created-molecule operator of
the pair's unique preimage. Operator factorization is a separate (5.28)
step; no broad pair coverage or factorization is inferred from reindexing.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

private theorem restriction_full {original restricted : MoleculeData}
    {components : Finset original.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization original restricted components)
    (full : original.IsFull) : restricted.IsFull := by
  apply (RawIncidence.isFull_iff_no_fixedEnd _).mpr
  intro edge fixed
  obtain ⟨originalEdge, rfl⟩ := restriction.edgeEquiv.surjective edge
  exact (RawIncidence.isFull_iff_no_fixedEnd _).mp full originalEdge.1
    ((restriction.edgeForm_map originalEdge).symm.trans fixed)

/-- Both printed coordinates have free ends, on the OLD physical pair quotient. -/
def physicalPairClassIsFull
    (pair : Definition510Equation526PhysicalPairClass N ell s parameters) : Prop :=
  Quotient.liftOn pair (fun pair => pair.retained.1.data.IsFull ∧ pair.discarded.data.IsFull)
    (fun _ _ ⟨⟨retained⟩, ⟨discarded⟩⟩ =>
      propext (and_congr retained.dataIso.isFull_iff.symm discarded.dataIso.isFull_iff.symm))

/-- The original complete-component split preserves and reflects free
ends; it loses no original edge, including edges on atom-free lines. -/
theorem physicalSplit_isFull_iff
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N) :
    split.source.2.2.1.data.IsFull ↔
      split.physicalEquation526Pair.retained.1.data.IsFull ∧
        split.physicalEquation526Pair.discarded.data.IsFull := by
  constructor
  · intro full
    constructor
    · change split.realization.retained.data.IsFull
      exact restriction_full split.realization.retainedRestriction full
    · exact restriction_full split.realization.discardedRestriction full
  · rintro ⟨retained, discarded⟩
    apply (RawIncidence.isFull_iff_no_fixedEnd _).mpr
    intro edge fixed
    rcases split.trace.component_mem_targetRetainedComponents_or_targetDiscardedComponents s_le_N
      (split.source.2.2.1.data.incidence.moleculeComponentOfEdge edge) with kept | dropped
    · have member : edge ∈ split.source.2.2.1.data.edgesInMoleculeComponents
          (split.trace.targetRetainedComponents s_le_N) :=
        (split.source.2.2.1.data.mem_edgesInMoleculeComponents_iff _ _).mpr kept
      exact (RawIncidence.isFull_iff_no_fixedEnd _).mp retained
        (split.realization.retainedRestriction.edgeEquiv ⟨edge, member⟩)
        ((split.realization.retainedRestriction.edgeForm_map ⟨edge, member⟩).trans fixed)
    · have member : edge ∈ split.source.2.2.1.data.edgesInMoleculeComponents
          (split.trace.targetDiscardedComponents s_le_N) :=
        (split.source.2.2.1.data.mem_edgesInMoleculeComponents_iff _ _).mpr dropped
      exact (RawIncidence.isFull_iff_no_fixedEnd _).mp discarded
        (split.realization.discardedRestriction.edgeEquiv ⟨edge, member⟩)
        ((split.realization.discardedRestriction.edgeForm_map ⟨edge, member⟩).trans fixed)

/-- The intrinsic free-end condition commutes with the already proved
physical forward map, independently of all its selected split witnesses. -/
theorem physicalForward_isFull_iff (two : 2 ≤ parameters.Lambda)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :
    physicalPairClassIsFull (definition510Equation526PhysicalForwardMap two cls) ↔
      physicalCreatedClassIsFull cls := by
  let split := definition510Equation526PhysicalSelectedSplit two cls
  have same : physicalPairClassIsFull (definition510Equation526PhysicalSplitPairProjection split) ↔
      physicalCreatedClassIsFull (definition510Equation526PhysicalSplitCreatedProjection split) :=
    (physicalSplit_isFull_iff split).symm
  rw [definition510Equation526PhysicalSelectedSplit_createdProjection] at same
  exact same

/-- Restrict the OLD paper-root equivalence by the proved free-end predicate. -/
def fullCreatedPaperPairEquiv (two : 2 ≤ parameters.Lambda) :
    {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
      physicalCreatedClassIsFull cls ∧ Definition510Equation525PhysicalCreatedClassHasPaperRoots cls} ≃
    {pair : Definition510Equation526PhysicalPaperRootRealizedPairClass N ell s parameters s_le_N two //
      physicalPairClassIsFull pair.1} := by
  let old := definition510Equation526PhysicalPaperRootForwardRangeEquiv
    (N := N) (ell := ell) (s_le_N := s_le_N) two
  let forward := fun cls : {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
      physicalCreatedClassIsFull cls ∧ Definition510Equation525PhysicalCreatedClassHasPaperRoots cls} =>
    (⟨old ⟨cls.1, cls.2.2⟩, (physicalForward_isFull_iff two cls.1).mpr cls.2.1⟩ :
      {pair : Definition510Equation526PhysicalPaperRootRealizedPairClass N ell s parameters s_le_N two //
        physicalPairClassIsFull pair.1})
  apply Equiv.ofBijective forward
  constructor
  · intro first second same
    have originals := old.injective (congrArg Subtype.val same)
    exact Subtype.ext (congrArg
      (fun cls : Definition510Equation525PhysicalPaperRootCreatedClass N ell s parameters s_le_N => cls.1) originals)
  · intro pair
    let original := old.symm pair.1
    have full : physicalCreatedClassIsFull original.1 := by
      apply (physicalForward_isFull_iff two original.1).mp
      change physicalPairClassIsFull (definition510Equation526PhysicalPaperRootForwardMap two original)
      rw [definition510Equation526PhysicalPaperRootForwardRangeEquiv_symm_apply_val]
      exact pair.2
    exact ⟨⟨original.1, full, original.2⟩, Subtype.ext (old.apply_symm_apply pair.1)⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- The complete created-molecule operator attached to the pair's unique
actual preimage. This is precisely the unsplit term retained in (5.26). -/
def physicalFullRealizedPairOperator
    (pair : {pair : Definition510Equation526PhysicalPaperRootRealizedPairClass N ell s parameters s_le_N two //
      physicalPairClassIsFull pair.1}) : Definition57LinearOperator (Definition51FullConfiguration d N) :=
  physicalCreatedClassOperator hd positive two tau ((fullCreatedPaperPairEquiv two).symm pair).1

/-- Actual truncated dynamics as the complete coefficient-one sum on the
free-ended paper-root pair image. Absolute summability and the common OUTPUT
conull set follow from the actual expansion and the proved finite bijection. -/
theorem ae_actualTruncatedOperator_eq_fullRealizedPairSum (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun pair : {pair : Definition510Equation526PhysicalPaperRootRealizedPairClass
            N ell s parameters s_le_N two // physicalPairClassIsFull pair.1} =>
          |physicalFullRealizedPairOperator hd positive two tau pair density output|) ∧
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            ∑' pair : {pair : Definition510Equation526PhysicalPaperRootRealizedPairClass
                N ell s parameters s_le_N two // physicalPairClassIsFull pair.1},
              physicalFullRealizedPairOperator hd positive two tau pair density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite {pair : Definition510Equation526PhysicalPaperRootRealizedPairClass
      N ell s parameters s_le_N two // physicalPairClassIsFull pair.1} :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  filter_upwards [ae_actualTruncatedOperator_eq_fullPaperRootSum
    (ell := ell) (s_le_N := s_le_N) hd positive two tau ellPositive] with output original
  intro density
  refine ⟨Summable.of_finite, ?_⟩
  rw [(original density).2]
  exact ((fullCreatedPaperPairEquiv two).symm.tsum_eq
    (fun cls => physicalCreatedClassOperator hd positive two tau cls.1 density output)).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
