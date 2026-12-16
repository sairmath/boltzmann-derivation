module

public import Boltzmann.HardSphere.Section5MarkedActualGeometricProduct

/-!
# Original retained operator as its complete actual marked composition

The original mixed update is read on the already proved marked partition.
The same forward null-image laws transport its supported equality to every
raw predecessor, before all signed densities. This is the actual operator
identity required by the original E_H recurrence.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)
private abbrev whole := markedActualRootedOneLayer split small
private abbrev localM (part : Part split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (retained split small) Hprev part

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private theorem local_disjoint {first second : Part split small Hprev} (different : first ≠ second) :
    Disjoint (localM split small Hprev first).molecule.labels.labelSet
      (localM split small Hprev second).molecule.labels.labelSet := by
  apply Finset.disjoint_left.mpr
  intro label inFirst inSecond
  obtain ⟨firstLine, firstLabel⟩ := ((localM split small Hprev first).molecule.labels.mem_labelSet label).mp inFirst
  obtain ⟨secondLine, secondLabel⟩ := ((localM split small Hprev second).molecule.labels.mem_labelSet label).mp inSecond
  have same := (retained split small).1.labels.injective
    ((definition514ComponentLineEmbedding_label (retained split small) Hprev first firstLine).trans
      (firstLabel.trans (secondLabel.symm.trans
        (definition514ComponentLineEmbedding_label (retained split small) Hprev second secondLine).symm)))
  exact different (congrArg Sigma.fst ((definition514ComponentLinesEquiv (retained split small) Hprev).injective same))

private theorem local_read_congr (part : Part split small Hprev)
    {first second : Definition51FullConfiguration d N}
    (same : ∀ label : Definition46ParticleLabel N,
      label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet → first label = second label)
    (label : Definition46ParticleLabel N)
    (member : label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet) :
    markedActualComponentUpdate split small Hprev roots hd positive tau part first label =
      markedActualComponentUpdate split small Hprev roots hd positive tau part second label := by
  obtain ⟨line, lineEq⟩ := ((localM split small Hprev part).molecule.labels.mem_labelSet label.1).mp member
  have physical : (⟨(localM split small Hprev part).molecule.labels line,
      markedActualComponentBounds split small Hprev roots part line⟩ : Definition46ParticleLabel N) = label :=
    Subtype.ext lineEq
  have inputs : canonicalPhysicalInput (localM split small Hprev part)
      (markedActualComponentBounds split small Hprev roots part) first =
      canonicalPhysicalInput (localM split small Hprev part)
        (markedActualComponentBounds split small Hprev roots part) second := by
    funext particle
    apply same
    exact ((localM split small Hprev part).molecule.labels.mem_labelSet _).mpr ⟨_, rfl⟩
  unfold markedActualComponentUpdate
  rw [← physical, canonicalGeometricUpdate_line, canonicalGeometricUpdate_line, inputs]

private def foldUpdates (parts : List (Part split small Hprev)) (initial : Definition51FullConfiguration d N) :=
  parts.foldr (fun part current => markedActualComponentUpdate split small Hprev roots hd positive tau part current) initial

private theorem fold_untouched (parts : List (Part split small Hprev))
    (initial : Definition51FullConfiguration d N) (label : Definition46ParticleLabel N)
    (absent : ∀ part ∈ parts, label.1 ∉ (localM split small Hprev part).molecule.labels.labelSet) :
    foldUpdates split small Hprev roots hd positive tau parts initial label = initial label := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
      change canonicalGeometricUpdate (localM split small Hprev part) _ _ hd positive tau tau.1
        (foldUpdates split small Hprev roots hd positive tau parts initial) label = _
      rw [canonicalGeometricUpdate_outside _ _ _ hd positive tau tau.1 _ label (absent part (List.mem_cons_self))]
      exact ih (fun next present => absent next (List.mem_cons_of_mem part present))

private theorem fold_on (parts : List (Part split small Hprev)) (distinct : parts.Nodup)
    (initial : Definition51FullConfiguration d N) (part : Part split small Hprev) (present : part ∈ parts)
    (label : Definition46ParticleLabel N)
    (member : label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet) :
    foldUpdates split small Hprev roots hd positive tau parts initial label =
      markedActualComponentUpdate split small Hprev roots hd positive tau part initial label := by
  induction parts with
  | nil => simp only [List.not_mem_nil] at present
  | cons next parts ih =>
      have noDup := List.nodup_cons.mp distinct
      change markedActualComponentUpdate split small Hprev roots hd positive tau next
        (foldUpdates split small Hprev roots hd positive tau parts initial) label = _
      by_cases equal : next = part
      · subst next
        apply local_read_congr split small Hprev roots hd positive tau part _ label member
        intro other belongs
        apply fold_untouched split small Hprev roots hd positive tau parts initial other
        intro next inside sameLabel
        exact Finset.disjoint_left.mp
          (local_disjoint split small Hprev (first := part) (second := next)
            (fun equal => noDup.1 (equal.symm ▸ inside))) belongs sameLabel
      · change canonicalGeometricUpdate (localM split small Hprev next) _ _ hd positive tau tau.1
          (foldUpdates split small Hprev roots hd positive tau parts initial) label = _
        rw [canonicalGeometricUpdate_outside _ _ _ hd positive tau tau.1 _ label
          (fun other => Finset.disjoint_left.mp (local_disjoint split small Hprev (Ne.symm equal)) member other)]
        exact ih noDup.2 ((List.mem_cons.mp present).resolve_left (Ne.symm equal))

/-- The complete product reads each component on its literal original labels,
including arbitrary inputs and every exceptional fallback. -/
theorem markedActualProductUpdate_component_read (part : Part split small Hprev)
    (initial : Definition51FullConfiguration d N) (label : Definition46ParticleLabel N)
    (member : label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet) :
    markedActualProductUpdate split small Hprev roots hd positive tau initial label =
      markedActualComponentUpdate split small Hprev roots hd positive tau part initial label :=
  fold_on split small Hprev roots hd positive tau _ (Finset.nodup_toList _) initial part
    (Finset.mem_toList.mpr (Finset.mem_univ _)) label member

/-- The original whole mixed flow equals the component product on its full
marked weight support, on one original-input conull set. -/
theorem ae_markedActualWholeUpdate_eq_product :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (∏ part : Part split small Hprev,
        markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial) ≠ 0 →
      canonicalGeometricUpdate (whole split small) (markedActualRootedDeletion split small roots)
          (markedActualRootedBounds split small roots) hd positive tau tau.1 initial =
        markedActualProductUpdate split small Hprev roots hd positive tau initial := by
  filter_upwards [ae_markedActualWholeUpdate_component_read split small Hprev roots hd positive tau]
    with initial reads
  intro active
  have each (part : Part split small Hprev) :
      markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp active) part (Finset.mem_univ _)
  funext label
  by_cases member : label.1 ∈ (whole split small).molecule.labels.labelSet
  · obtain ⟨line, lineEq⟩ := ((whole split small).molecule.labels.mem_labelSet label.1).mp member
    obtain ⟨⟨part, localLine⟩, lineRead⟩ := (definition514ComponentLinesEquiv (retained split small) Hprev).surjective line
    have localMem : label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet := by
      apply ((localM split small Hprev part).molecule.labels.mem_labelSet label.1).mpr
      refine ⟨localLine, ?_⟩
      exact (definition514ComponentLineEmbedding_label (retained split small) Hprev part localLine).symm.trans
        ((congrArg (retained split small).1.labels lineRead).trans lineEq)
    exact (reads each part label localMem).trans
      (markedActualProductUpdate_component_read split small Hprev roots hd positive tau part initial label localMem).symm
  · rw [canonicalGeometricUpdate_outside _ _ _ hd positive tau tau.1 initial label member]
    symm
    apply fold_untouched split small Hprev roots hd positive tau _ initial label
    intro part _ localMem
    obtain ⟨line, lineEq⟩ := ((localM split small Hprev part).molecule.labels.mem_labelSet label.1).mp localMem
    exact member (((whole split small).molecule.labels.mem_labelSet label.1).mpr
      ⟨definition514ComponentLineEmbedding (retained split small) Hprev part line,
        (definition514ComponentLineEmbedding_label (retained split small) Hprev part line).trans lineEq⟩)

/-- The original retained raw operator is the full composition of its
actual marked local operators, on one output conull set before all signed
inputs. Every residual, multiplier and raw predecessor is retained. -/
theorem ae_sourceRetainedOperator_eq_markedComposition :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
          (fun initial => sourceRetainedOrderedFactor hd positive tau split initial * density initial) output =
        (Finset.univ.toList : List (Part split small Hprev)).foldr
          (fun part current => markedActualLocalOperator split small Hprev roots hd positive tau part current) density output := by
  let first := canonicalGeometricUpdate (whole split small) (markedActualRootedDeletion split small roots)
    (markedActualRootedBounds split small roots) hd positive tau tau.1
  let second := markedActualProductUpdate split small Hprev roots hd positive tau
  let signed := fun initial : Definition51FullConfiguration d N =>
    ∏ part : Part split small Hprev,
      markedActualComponentSignedWeight split small Hprev roots hd positive tau part initial
  let weight := fun initial : Definition51FullConfiguration d N =>
    ∏ part : Part split small Hprev,
      markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial
  let support := {initial | weight initial ≠ 0}
  have weights : signed =ᵐ[volume] weight := by
    have all := ae_all_iff.mpr (fun part : Part split small Hprev =>
      ae_markedActualComponentSignedWeight_eq_local split small Hprev roots hd positive tau part)
    filter_upwards [all] with initial each
    exact Finset.prod_congr rfl (fun part _ => each part)
  have good : ∀ᵐ initial ∂volume,
      (initial ∈ support ↔ initial ∈ support) ∧ (initial ∈ support → first initial = second initial) := by
    filter_upwards [ae_markedActualWholeUpdate_eq_product split small Hprev roots hd positive tau]
      with initial same
    exact ⟨Iff.rfl, same⟩
  have finite (output : Definition51FullConfiguration d N) :
      {initial | first initial = output ∧ initial ∈ support}.Finite :=
    (canonicalGeometricUpdate_finite_fiber (whole split small) (markedActualRootedDeletion split small roots)
      (markedActualRootedBounds split small roots) hd positive tau tau.1 output).subset (fun _ member => member.1)
  have badNull := canonicalGeometricUpdate_null_image (whole split small) (markedActualRootedDeletion split small roots)
    (markedActualRootedBounds split small roots) hd positive tau tau.1
    {initial | signed initial ≠ weight initial} (ae_iff.mp weights)
  filter_upwards [ae_sourceRetainedOperator_eq_markedWeightedUpdate split small Hprev roots hd positive tau,
    measure_eq_zero_iff_ae_notMem.mp badNull,
    Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
      first second support support good
      (fun bad null => canonicalGeometricUpdate_null_image (whole split small)
        (markedActualRootedDeletion split small roots) (markedActualRootedBounds split small roots)
        hd positive tau tau.1 _ (measure_mono_null Set.inter_subset_left null))
      (fun bad null => markedActualProductUpdate_null_image split small Hprev roots hd positive tau _
        (measure_mono_null Set.inter_subset_left null)) finite] with output original avoids raw
  intro density
  have weightRead : phaseFiberSumReal first (fun initial => signed initial * density initial) output =
      phaseFiberSumReal first (fun initial => weight initial * density initial) output := by
    apply tsum_congr
    intro initial
    have equal : signed initial.1 = weight initial.1 := by
      by_contra different
      exact avoids ⟨initial.1, different, initial.2⟩
    exact congrArg (fun value => value * density initial.1) equal
  have indicator : support.indicator (fun initial => weight initial * density initial) =
      (fun initial => weight initial * density initial) := by
    funext initial
    by_cases active : weight initial ≠ 0
    · exact Set.indicator_of_mem active _
    · rw [Set.indicator_of_notMem active, not_not.mp active, zero_mul]
  have flowRead : phaseFiberSumReal first (fun initial => weight initial * density initial) output =
      phaseFiberSumReal second (fun initial => weight initial * density initial) output := by
    have same := (raw.1 (fun initial => weight initial * density initial)).2.2
    rw [indicator] at same
    exact same
  exact (original density).trans (weightRead.trans (flowRead.trans
    (congrFun (markedActualProductOperator_eq_composition split small Hprev roots hd positive tau density) output)))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
