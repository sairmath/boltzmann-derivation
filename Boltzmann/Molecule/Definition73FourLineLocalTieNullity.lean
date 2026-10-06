module

public import Boltzmann.Molecule.Definition73SelectedLinePhaseCoordinates
public import Boltzmann.Molecule.Definition73FourPhaseLocalTieNullity

/-!
# Equal-time nullity for the actual four-line local law

Locked source: arXiv:2408.07818v3, Definition 3.1(2), equations
(7.3)--(7.4), Remark 7.4(1), and the local calculation (7.15), printed
pages 26 and 64--66. Four selected ORIGINAL lines supply two literal
ordered incoming phase pairs. The kernel below is the genuine parallel
local phase--time law pulled back by precisely those four readers.

For an injective selection, the actual selected/complement chart factors
ordinary ALL-line reference volume. The complementary phase space is
retained, including empty and atom-free lines, and its volume may be
infinite. Tonelli puts the complement outside the selected-coordinate
integral. The latter is zero by the actual four-phase packing and local
equal-time nullity; integrating zero over the complement is still zero.
In particular no claim identifies the projection of ALL-line volume with
four-phase volume, or bounds that projection by four-phase volume.

Any input measure dominated by ALL-line volume inherits this nullity by
bind monotonicity. No factorization, s-finiteness, finite mass or Markov
premise is imposed on that input. Both C/O kinds and all real output times
remain; dimension and radius positivity are the local coarea assumptions.
This is a four-line LOCAL law, not an identification of two actual history
steps, a first-tie nullity theorem, or a whole associated-measure claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The genuine parallel local law reads exactly the selected 00/01 and
10/11 phase pairs from the original ALL-line phase configuration. -/
def definition73FourLineParallelRegularContactKernel
    (first second : AtomKind) (epsilon : ℝ) (selected : Fin 2 × Fin 2 → M.Line) :
    Kernel (Definition73LinePhaseConfiguration d M)
      (((PhasePoint d × PhasePoint d) × ℝ) × ((PhasePoint d × PhasePoint d) × ℝ)) :=
  let kernel := fun kind : AtomKind ↦
    (definition73PhaseTimeRegularContactKernel d kind).comap
      (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
      (measurable_const.prodMk measurable_id)
  (kernel first ∥ₖ kernel second).comap
    (fun phases : Definition73LinePhaseConfiguration d M ↦
      ((phases (selected (0, 0)), phases (selected (0, 1))),
        (phases (selected (1, 0)), phases (selected (1, 1))))) (by fun_prop)

/-- The literal fiber is the product of the two original local fibers.
Their actual s-finiteness, not a fallback zero definition, justifies this. -/
theorem definition73FourLineParallelRegularContactKernel_apply
    (first second : AtomKind) (epsilon : ℝ) (selected : Fin 2 × Fin 2 → M.Line)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73FourLineParallelRegularContactKernel first second epsilon selected phases =
      (definition73PhaseTimeRegularContactKernel d first
        (epsilon, (phases (selected (0, 0)), phases (selected (0, 1))))).prod
      (definition73PhaseTimeRegularContactKernel d second
        (epsilon, (phases (selected (1, 0)), phases (selected (1, 1))))) := by
  letI : ∀ kind, IsSFiniteKernel (definition73PhaseTimeRegularContactKernel d kind) :=
    fun kind ↦ isSFiniteKernel_definition73PhaseTimeRegularContactKernel d kind
  simp only [definition73FourLineParallelRegularContactKernel,
    Kernel.comap_apply, Kernel.parallelComp_apply]

/-- Reference ALL-line volume gives zero equal-time mass. The exact
complementary volume remains in Tonelli's integral and may be infinite. -/
theorem definition73FourLineParallelRegularContactKernel_time_diagonal_null
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (selected : Fin 2 × Fin 2 → M.Line) (hinjective : Function.Injective selected)
    (first second : AtomKind) :
    (definition73FourLineParallelRegularContactKernel first second epsilon selected ∘ₘ
      (volume : Measure (Definition73LinePhaseConfiguration d M)))
        {outputs | outputs.1.2 = outputs.2.2} = 0 := by
  let kernel := fun kind : AtomKind ↦
    (definition73PhaseTimeRegularContactKernel d kind).comap
      (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
      (measurable_const.prodMk measurable_id)
  let event : Set (((PhasePoint d × PhasePoint d) × ℝ) ×
      ((PhasePoint d × PhasePoint d) × ℝ)) :=
    {outputs | outputs.1.2 = outputs.2.2}
  have measurableEvent : MeasurableSet event :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  let mass : ((Fin 2 × Fin 2) → PhasePoint d) → ℝ≥0∞ := fun phases ↦
    (kernel first ∥ₖ kernel second) (definition73FourPhaseMeasurableEquiv d phases) event
  have measurableMass : Measurable mass :=
    ((kernel first ∥ₖ kernel second).measurable_coe measurableEvent).comp
      (definition73FourPhaseMeasurableEquiv d).measurable
  have pairNull : (∫⁻ pairs,
      (kernel first ∥ₖ kernel second) pairs event
        ∂((volume : Measure (PhasePoint d × PhasePoint d)).prod
          (volume : Measure (PhasePoint d × PhasePoint d)))) = 0 := by
    have result := definition73ParallelPairRegularContactKernel_time_diagonal_null
      hd he first second
    change ((kernel first ∥ₖ kernel second) ∘ₘ
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod volume)) event = 0 at result
    rw [Measure.bind_apply measurableEvent (Kernel.aemeasurable _)] at result
    exact result
  have selectedNull : (∫⁻ phases, mass phases
      ∂(volume : Measure ((Fin 2 × Fin 2) → PhasePoint d))) = 0 :=
    ((measurePreserving_definition73FourPhaseMeasurableEquiv d).lintegral_comp
      ((kernel first ∥ₖ kernel second).measurable_coe measurableEvent)).trans pairNull
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure ((Fin 2 × Fin 2) → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let complement := {line : M.Line // line ∉ Set.range selected} → PhasePoint d
  letI : SigmaFinite (volume : Measure complement) := by
    dsimp only [complement]
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have measurableTest : Measurable
      (fun coordinates : ((Fin 2 × Fin 2) → PhasePoint d) × complement ↦ mass coordinates.1) :=
    measurableMass.comp measurable_fst
  change (definition73FourLineParallelRegularContactKernel first second epsilon selected ∘ₘ
    (volume : Measure (Definition73LinePhaseConfiguration d M))) event = 0
  rw [Measure.bind_apply measurableEvent (Kernel.aemeasurable _)]
  calc
    _ = ∫⁻ coordinates : ((Fin 2 × Fin 2) → PhasePoint d) × complement,
        mass coordinates.1
          ∂((volume : Measure ((Fin 2 × Fin 2) → PhasePoint d)).prod
            (volume : Measure complement)) := by
      have transport :=
        (measurePreserving_definition73SelectedLinePhaseMeasurableEquiv
          (d := d) selected hinjective).lintegral_comp measurableTest
      exact transport
    _ = ∫⁻ _ : complement, ∫⁻ phases, mass phases
        ∂(volume : Measure ((Fin 2 × Fin 2) → PhasePoint d)) :=
      lintegral_prod_symm _ measurableTest.aemeasurable
    _ = 0 := by simp_rw [selectedNull, lintegral_zero]

/-- Any input below ordinary ALL-line volume has the same local null
event, without factorization or a measure-class premise on that input. -/
theorem definition73FourLineParallelRegularContactKernel_time_diagonal_null_of_le_volume
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (selected : Fin 2 × Fin 2 → M.Line) (hinjective : Function.Injective selected)
    (first second : AtomKind) (input : Measure (Definition73LinePhaseConfiguration d M))
    (input_le : input ≤ (volume : Measure (Definition73LinePhaseConfiguration d M))) :
    (definition73FourLineParallelRegularContactKernel first second epsilon selected ∘ₘ input)
      {outputs | outputs.1.2 = outputs.2.2} = 0 := by
  have measurableEvent : MeasurableSet
      ({outputs | outputs.1.2 = outputs.2.2} :
        Set (((PhasePoint d × PhasePoint d) × ℝ) × ((PhasePoint d × PhasePoint d) × ℝ))) :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  refine le_antisymm ?_ bot_le
  calc
    _ ≤ (definition73FourLineParallelRegularContactKernel first second epsilon selected ∘ₘ
        (volume : Measure (Definition73LinePhaseConfiguration d M)))
          {outputs | outputs.1.2 = outputs.2.2} := by
      rw [Measure.bind_apply measurableEvent (Kernel.aemeasurable _),
        Measure.bind_apply measurableEvent (Kernel.aemeasurable _)]
      exact lintegral_mono' input_le le_rfl
    _ = 0 := definition73FourLineParallelRegularContactKernel_time_diagonal_null
      hd he selected hinjective first second

end

end Boltzmann.Molecule
