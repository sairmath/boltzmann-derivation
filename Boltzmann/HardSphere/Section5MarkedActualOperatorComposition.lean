module

public import Boltzmann.HardSphere.Section5MarkedActualWeightLocality
public import Boltzmann.HardSphere.Definition514AmbientComponentConfigurationSupports

/-!
# Actual marked raw operators compose with every complete local multiplier

The original marked line partition makes each geometric update leave all
other weights unchanged. Existing genuine finite fibers and signed raw
fiber composition then give the weighted operator product for arbitrary
coupled signed densities. The original residual slot is included. The
comparison with the original whole mixed update is a separate consumer.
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
private abbrev localM (part : Part split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (retained split small) Hprev part

private theorem labels_disjoint {first second : Part split small Hprev} (different : first ≠ second) :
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

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The marked component's own actual mixed geometric update on the original physical space. -/
def markedActualComponentUpdate (part : Part split small Hprev) :=
  canonicalGeometricUpdate (localM split small Hprev part) (markedActualDeletion split small Hprev roots part)
    (markedActualComponentBounds split small Hprev roots part) hd positive tau tau.1

/-- The full local signed weight on every raw predecessor of that same update. -/
def markedActualLocalOperator (part : Part split small Hprev)
    (density : Definition51FullConfiguration d N → ℝ) :=
  phaseFiberSumReal (markedActualComponentUpdate split small Hprev roots hd positive tau part)
    (fun initial => markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial * density initial)

private def updateFold (parts : List (Part split small Hprev)) (initial : Definition51FullConfiguration d N) :=
  parts.foldr (fun part current => markedActualComponentUpdate split small Hprev roots hd positive tau part current) initial

private theorem fold_outside (parts : List (Part split small Hprev))
    (part : Part split small Hprev) (absent : part ∉ parts)
    (initial : Definition51FullConfiguration d N) (label : Definition46ParticleLabel N)
    (member : label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet) :
    updateFold split small Hprev roots hd positive tau parts initial label = initial label := by
  induction parts with
  | nil => rfl
  | cons next parts ih =>
      have different : part ≠ next := fun same => absent (by simp only [same, List.mem_cons, true_or])
      have outside : label.1 ∉ (localM split small Hprev next).molecule.labels.labelSet :=
        fun inside => Finset.disjoint_left.mp (labels_disjoint split small Hprev different) member inside
      change markedActualComponentUpdate split small Hprev roots hd positive tau next
        (updateFold split small Hprev roots hd positive tau parts initial) label = _
      unfold markedActualComponentUpdate
      rw [canonicalGeometricUpdate_outside (localM split small Hprev next)
        (markedActualDeletion split small Hprev roots next) (markedActualComponentBounds split small Hprev roots next)
        hd positive tau tau.1 _ label outside]
      exact ih (fun present => absent (List.mem_cons_of_mem next present))

private theorem fold_weight (parts : List (Part split small Hprev))
    (part : Part split small Hprev) (absent : part ∉ parts) (initial : Definition51FullConfiguration d N) :
    markedActualComponentLocalWeight split small Hprev roots hd positive tau part
        (updateFold split small Hprev roots hd positive tau parts initial) =
      markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial :=
  markedActualComponentLocalWeight_input_congr split small Hprev roots hd positive tau part
    (fold_outside split small Hprev roots hd positive tau parts part absent initial)

private theorem fold_finite (parts : List (Part split small Hprev)) :
    ∀ output : Definition51FullConfiguration d N,
      {initial | updateFold split small Hprev roots hd positive tau parts initial = output}.Finite := by
  induction parts with
  | nil => exact fun output => Set.finite_singleton output
  | cons part parts ih =>
      intro output
      have finite := canonicalGeometricUpdate_finite_fiber (localM split small Hprev part)
        (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
        hd positive tau tau.1 output
      exact finite.preimage' (fun intermediate _ => ih intermediate)

private theorem fold_operator (parts : List (Part split small Hprev)) (distinct : parts.Nodup)
    (density : Definition51FullConfiguration d N → ℝ) :
    phaseFiberSumReal (updateFold split small Hprev roots hd positive tau parts)
      (fun initial => (∏ part ∈ parts.toFinset,
        markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial) * density initial) =
      parts.foldr (fun part current => markedActualLocalOperator split small Hprev roots hd positive tau part current) density := by
  induction parts with
  | nil =>
      simp only [List.toFinset_nil, Finset.prod_empty, one_mul]
      exact funext (phaseFiberSumReal_id density)
  | cons part parts ih =>
      have nodup := List.nodup_cons.mp distinct
      have finite := canonicalGeometricUpdate_finite_fiber (localM split small Hprev part)
        (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
        hd positive tau tau.1
      change ∀ output, {initial | markedActualComponentUpdate split small Hprev roots hd positive tau part initial = output}.Finite at finite
      funext output
      have absent : part ∉ parts.toFinset := by simpa only [List.mem_toFinset] using nodup.1
      simp only [List.toFinset_cons, Finset.prod_insert absent]
      change phaseFiberSumReal
        (markedActualComponentUpdate split small Hprev roots hd positive tau part ∘
          updateFold split small Hprev roots hd positive tau parts)
        (fun initial => (_ * _) * density initial) output = _
      rw [phaseFiberSumReal_comp _ _ (fold_finite split small Hprev roots hd positive tau parts) finite]
      have inner (middle : Definition51FullConfiguration d N) :
          phaseFiberSumReal (updateFold split small Hprev roots hd positive tau parts)
              (fun initial => (markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial *
                ∏ next ∈ parts.toFinset,
                  markedActualComponentLocalWeight split small Hprev roots hd positive tau next initial) * density initial) middle =
            markedActualComponentLocalWeight split small Hprev roots hd positive tau part middle *
              phaseFiberSumReal (updateFold split small Hprev roots hd positive tau parts)
                (fun initial => (∏ next ∈ parts.toFinset,
                  markedActualComponentLocalWeight split small Hprev roots hd positive tau next initial) * density initial) middle := by
        rw [phaseFiberSumReal, phaseFiberSumReal, ← tsum_mul_left]
        apply tsum_congr
        intro initial
        have same := fold_weight split small Hprev roots hd positive tau parts part nodup.1 initial.1
        rw [initial.2] at same
        rw [same, mul_assoc]
      change phaseFiberSumReal _ _ output =
        markedActualLocalOperator split small Hprev roots hd positive tau part _ output
      unfold markedActualLocalOperator
      apply tsum_congr
      intro middle
      rw [inner, ih nodup.2]
      rfl

/-- Compose every original residual/single mixed update exactly once. -/
def markedActualProductUpdate :=
  updateFold split small Hprev roots hd positive tau (Finset.univ.toList : List (Part split small Hprev))

/-- Every complete raw fiber is finite, with no input summability premise. -/
theorem markedActualProductUpdate_finite_fiber (output : Definition51FullConfiguration d N) :
    {initial | markedActualProductUpdate split small Hprev roots hd positive tau initial = output}.Finite :=
  fold_finite split small Hprev roots hd positive tau _ output

/-- The actual product preserves forward null images, including every complement and fallback. -/
theorem markedActualProductUpdate_null_image (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
    volume (markedActualProductUpdate split small Hprev roots hd positive tau '' bad) = 0 := by
  have each (parts : List (Part split small Hprev)) :
      volume (updateFold split small Hprev roots hd positive tau parts '' bad) = 0 := by
    induction parts with
    | nil => simpa only [updateFold, List.foldr_nil, Set.image_id'] using null
    | cons part parts ih =>
        have next := canonicalGeometricUpdate_null_image (localM split small Hprev part)
          (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
          hd positive tau tau.1 _ ih
        simpa only [Set.image_image, updateFold, List.foldr_cons, markedActualComponentUpdate] using next
  exact each _

/-- All complete actual marked multipliers and every raw predecessor give
the literal local-operator composition for arbitrary coupled signed input. -/
theorem markedActualProductOperator_eq_composition (density : Definition51FullConfiguration d N → ℝ) :
    phaseFiberSumReal (markedActualProductUpdate split small Hprev roots hd positive tau)
      (fun initial => (∏ part : Part split small Hprev,
        markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial) * density initial) =
      (Finset.univ.toList : List (Part split small Hprev)).foldr
        (fun part current => markedActualLocalOperator split small Hprev roots hd positive tau part current) density := by
  simpa only [Finset.toList_toFinset, markedActualProductUpdate] using fold_operator split small Hprev roots hd positive tau
    (Finset.univ.toList : List (Part split small Hprev)) (Finset.nodup_toList _) density

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
