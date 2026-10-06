module

public import Boltzmann.Molecule.Definition73LocalContactTimeNullity
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Actual four-phase reference coordinates and two local equal-time nullity

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), Remark
7.4(1), and the local calculation (7.15), printed pages 64--66. The four
phase coordinates retain their literal two-atom, two-branch indexing.
Currying and the actual Fin-2 measurable equivalence pack them as two
ordered incoming phase pairs. Finite Pi rectangles and the Fin-2 volume
formula prove the exact ordinary reference-volume identity, with scalar one.

For the two genuine fixed-radius phase--time contact kernels, their
parallel action on the product of ordinary incoming pair volumes equals
the product of the two individually integrated local laws. Actual local
kernel s-finiteness is derived before applying the parallel-product APIs;
their non-s-finite zero fallback is never used. The proved local time
absolute continuity then makes the literal equal-output-time event null.

The same event is null for any input measure dominated by this reference
volume. That input is not required to factor, be s-finite or have finite
mass. Both atom kinds, all real times and genuine zero fibers remain.
Positive dimension and radius are only needed for the local time-nullity
theorems. No actual history independence, prefix representation, whole
associated-measure nullity, strict sector or physical indicator is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual four coordinates are grouped by atom first, with the
original ordered two branches inside each pair. -/
def definition73FourPhaseMeasurableEquiv (d : ℕ) :
    ((Fin 2 × Fin 2) → PhasePoint d) ≃ᵐ
      ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d)) :=
  (MeasurableEquiv.curry (Fin 2) (Fin 2) (PhasePoint d)).trans
    ((MeasurableEquiv.finTwoArrow : (Fin 2 → Fin 2 → PhasePoint d) ≃ᵐ
      ((Fin 2 → PhasePoint d) × (Fin 2 → PhasePoint d))).trans
        (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow MeasurableEquiv.finTwoArrow))

/-- The coordinate order is literally 00, 01 in the first pair and 10, 11
in the second pair. -/
theorem definition73FourPhaseMeasurableEquiv_apply
    {d : ℕ} (phases : (Fin 2 × Fin 2) → PhasePoint d) :
    definition73FourPhaseMeasurableEquiv d phases =
      ((phases (0, 0), phases (0, 1)), (phases (1, 0), phases (1, 1))) := rfl

private theorem measurePreserving_fourPhaseCurry (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin 2) (Fin 2) (PhasePoint d))
      (volume : Measure ((Fin 2 × Fin 2) → PhasePoint d))
      (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure (Fin 2 → PhasePoint d)))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let e := MeasurableEquiv.curry (Fin 2) (Fin 2) (PhasePoint d)
  have inverse : MeasurePreserving e.symm
      (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure (Fin 2 → PhasePoint d))))
      (volume : Measure ((Fin 2 × Fin 2) → PhasePoint d)) := by
    refine ⟨e.symm.measurable, ?_⟩
    change (Measure.pi (fun _ : Fin 2 ↦
      (volume : Measure (Fin 2 → PhasePoint d)))).map e.symm =
      Measure.pi (fun _ : Fin 2 × Fin 2 ↦ (volume : Measure (PhasePoint d)))
    symm
    apply Measure.pi_eq
    intro sets measurableSets
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi measurableSets)]
    have preimage : e.symm ⁻¹' Set.pi Set.univ sets =
        Set.pi Set.univ (fun i : Fin 2 ↦ Set.pi Set.univ (fun j : Fin 2 ↦ sets (i, j))) := by
      ext rows
      change (∀ index ∈ (Set.univ : Set (Fin 2 × Fin 2)),
        rows index.1 index.2 ∈ sets index) ↔
          (∀ i ∈ (Set.univ : Set (Fin 2)), ∀ j ∈ (Set.univ : Set (Fin 2)),
            rows i j ∈ sets (i, j))
      simp only [Set.mem_univ, forall_const, Prod.forall]
    rw [preimage, volume_pi, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun index : Fin 2 × Fin 2 ↦
      (volume : Measure (PhasePoint d)) (sets index))).symm
  exact inverse.symm e.symm

/-- Ordinary four-coordinate Pi volume becomes precisely the product of
the two ordinary ordered-pair phase volumes. -/
theorem measurePreserving_definition73FourPhaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (definition73FourPhaseMeasurableEquiv d)
      (volume : Measure ((Fin 2 × Fin 2) → PhasePoint d))
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod
        (volume : Measure (PhasePoint d × PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Fin 2 → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have rows := volume_preserving_finTwoArrow (Fin 2 → PhasePoint d)
  have pairs := (volume_preserving_finTwoArrow (PhasePoint d)).prod
    (volume_preserving_finTwoArrow (PhasePoint d))
  exact pairs.comp (rows.comp (measurePreserving_fourPhaseCurry d))

/-- The actual parallel pair kernels integrated against their reference
input product give the product of the actual integrated local laws. -/
theorem definition73ParallelPairRegularContactKernel_comp_volume
    (d : ℕ) (epsilon : ℝ) (first second : AtomKind) :
    let kernel := fun kind : AtomKind ↦
      (definition73PhaseTimeRegularContactKernel d kind).comap
        (fun input : PhasePoint d × PhasePoint d ↦ (epsilon, input))
        (measurable_const.prodMk measurable_id)
    (kernel first ∥ₖ kernel second) ∘ₘ
        ((volume : Measure (PhasePoint d × PhasePoint d)).prod
          (volume : Measure (PhasePoint d × PhasePoint d))) =
      (kernel first ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d))).prod
        (kernel second ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d))) := by
  let kernel := fun kind : AtomKind ↦
    (definition73PhaseTimeRegularContactKernel d kind).comap
      (fun input : PhasePoint d × PhasePoint d ↦ (epsilon, input))
      (measurable_const.prodMk measurable_id)
  letI : ∀ kind, IsSFiniteKernel (kernel kind) := fun kind ↦ by
    letI := isSFiniteKernel_definition73PhaseTimeRegularContactKernel d kind
    dsimp only [kernel]
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
    infer_instance
  change (kernel first ∥ₖ kernel second) ∘ₘ
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod volume) =
    (kernel first ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d))).prod
      (kernel second ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d)))
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp, Kernel.id_comp, Kernel.comp_id]

/-- Under ordinary reference input volume, the genuine parallel C/O
contact law assigns zero mass to equality of its two original real times. -/
theorem definition73ParallelPairRegularContactKernel_time_diagonal_null
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (first second : AtomKind) :
    let kernel := fun kind : AtomKind ↦
      (definition73PhaseTimeRegularContactKernel d kind).comap
        (fun input : PhasePoint d × PhasePoint d ↦ (epsilon, input))
        (measurable_const.prodMk measurable_id)
    ((kernel first ∥ₖ kernel second) ∘ₘ
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod
        (volume : Measure (PhasePoint d × PhasePoint d))))
          {outputs | outputs.1.2 = outputs.2.2} = 0 := by
  dsimp only
  rw [definition73ParallelPairRegularContactKernel_comp_volume]
  exact definition73PhaseTimeRegularContactKernel_prod_time_diagonal_null hd he first second

/-- No factorization of the actual input is needed: domination by the
reference four-phase volume suffices for the same equal-time nullity. -/
theorem definition73ParallelPairRegularContactKernel_time_diagonal_null_of_le_volume
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (first second : AtomKind)
    (input : Measure ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d)))
    (input_le : input ≤ (volume : Measure (PhasePoint d × PhasePoint d)).prod
      (volume : Measure (PhasePoint d × PhasePoint d))) :
    let kernel := fun kind : AtomKind ↦
      (definition73PhaseTimeRegularContactKernel d kind).comap
        (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
        (measurable_const.prodMk measurable_id)
    ((kernel first ∥ₖ kernel second) ∘ₘ input)
      {outputs | outputs.1.2 = outputs.2.2} = 0 := by
  let kernel := fun kind : AtomKind ↦
    (definition73PhaseTimeRegularContactKernel d kind).comap
      (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
      (measurable_const.prodMk measurable_id)
  have reference := definition73ParallelPairRegularContactKernel_time_diagonal_null
    hd he first second
  have measurableEvent : MeasurableSet
      ({outputs | outputs.1.2 = outputs.2.2} :
        Set (((PhasePoint d × PhasePoint d) × ℝ) × ((PhasePoint d × PhasePoint d) × ℝ))) :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  change ((kernel first ∥ₖ kernel second) ∘ₘ input)
    {outputs | outputs.1.2 = outputs.2.2} = 0
  refine le_antisymm ?_ bot_le
  calc
    _ ≤ ((kernel first ∥ₖ kernel second) ∘ₘ
        ((volume : Measure (PhasePoint d × PhasePoint d)).prod volume))
          {outputs | outputs.1.2 = outputs.2.2} := by
      rw [Measure.bind_apply measurableEvent (Kernel.aemeasurable _),
        Measure.bind_apply measurableEvent (Kernel.aemeasurable _)]
      exact lintegral_mono' input_le le_rfl
    _ = 0 := reference

end

end Boltzmann.Molecule
