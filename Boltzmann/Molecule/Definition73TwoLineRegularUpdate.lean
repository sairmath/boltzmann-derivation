module

public import Boltzmann.Molecule.Definition73TwoLinePhaseCoordinates
public import Boltzmann.Molecule.Definition73ProductUpdateDomination
public import Boltzmann.Molecule.Definition73CollisionOutgoingNonsingularity
public import Boltzmann.Molecule.Definition73OverlapOutgoingNonsingularity

/-!
# The actual regular C/O update on two original particle lines

Locked source: arXiv:2408.07818v3, Definitions 3.1(2) and 7.3(1)--(2),
equations (7.3)--(7.4) and Remark 7.4(1), printed pages 25--26 and 64--65.
The original fixed-epsilon phase--time regular-contact kernel updates the
ordered phases of two actual distinct particle lines. Its output time is
forgotten here; every other original line phase is retained literally.

The definition conjugates the genuine product-coordinate update by the
proved two-line measurable chart. Its fiber is proved equal to the map of
the ACTUAL local kernel by the two original Function.update operations.
The bind/chart square holds for every input measure, without finiteness.

Only ordinary REFERENCE volume factors into pair and complement. The C
and O outgoing-volume bounds give all-line domination for any input below
that reference volume; the input need not factor or be independent. The
common domination statement retains positive dimension and radius, while
the kernel, exact readers and conjugation allow every real epsilon and d.
Empty complementary carriers and original lines without atoms remain.

This is a constructed two-line local kernel, not yet an identification
with a scheduled or stopped historical frontier kernel. No actual history
input domination, fixed-bottom absolute continuity, first-tie nullity,
physical indicator or ordinary-time replacement is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

-- These are proved s-finiteness results for the actual kernels, not new
-- assumptions or a reason to select any totalized zero branch.
attribute [local instance] isSFiniteKernel_definition73PhaseTimeRegularContactKernel
attribute [local instance] isSFiniteKernel_definition73ProductUpdateKernel

private theorem map_comp_conjugate
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (κ : Kernel B B) (μ : Measure A) :
    (((κ.comap e e.measurable).map e.symm) ∘ₘ μ).map e = κ ∘ₘ μ.map e := by
  ext s hs
  have preimage : e.symm ⁻¹' (e ⁻¹' s) = s := by
    ext output
    simp only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
  rw [Measure.map_apply e.measurable hs,
    Measure.bind_apply (hs.preimage e.measurable) (Kernel.aemeasurable _),
    Measure.bind_apply hs κ.aemeasurable,
    lintegral_map (κ.measurable_coe hs) e.measurable]
  apply lintegral_congr
  intro input
  rw [Kernel.map_apply _ e.symm.measurable, Kernel.comap_apply,
    Measure.map_apply e.symm.measurable (hs.preimage e.measurable), preimage]

/-- Apply the actual local regular-contact kernel to two ordered original
lines, retaining the entire complement and forgetting only its output time. -/
def definition73TwoLineRegularUpdateKernel {M : RawIncidence} {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (first second : M.Line) (hne : first ≠ second) :
    Kernel (Definition73LinePhaseConfiguration d M) (Definition73LinePhaseConfiguration d M) :=
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) first second hne
  let κ := (definition73PhaseTimeRegularContactKernel d kind).comap
    (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
    (measurable_const.prodMk measurable_id)
  ((definition73ProductUpdateKernel κ).comap chart chart.measurable).map chart.symm

/-- The exact fiber is the original ordered local phase--time fiber mapped
by the two literal line-coordinate writes; no input phases are copied anew. -/
theorem definition73TwoLineRegularUpdateKernel_apply {M : RawIncidence} {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73TwoLineRegularUpdateKernel kind epsilon first second hne phases =
      (definition73PhaseTimeRegularContactKernel d kind
        (epsilon, (phases first, phases second))).map (fun output ↦
          Function.update (Function.update phases first output.1.1) second output.1.2) := by
  let e := definition73TwoLinePhaseMeasurableEquiv (d := d) first second hne
  let κ := (definition73PhaseTimeRegularContactKernel d kind).comap
    (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
    (measurable_const.prodMk measurable_id)
  have inputPair : (e phases).1 = (phases first, phases second) :=
    congrArg Prod.fst (definition73TwoLinePhaseMeasurableEquiv_apply first second hne phases)
  have update (output : (PhasePoint d × PhasePoint d) × ℝ) :
      e.symm (output.1, (e phases).2) =
        Function.update (Function.update phases first output.1.1) second output.1.2 := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (definition73TwoLinePhaseMeasurableEquiv_update
      first second hne phases output.1).symm
  change (((definition73ProductUpdateKernel κ).comap e e.measurable).map e.symm) phases = _
  rw [Kernel.map_apply _ e.symm.measurable, Kernel.comap_apply,
    definition73ProductUpdateKernel_apply,
    Measure.map_map e.symm.measurable (measurable_fst.prodMk measurable_const)]
  change (κ (e phases).1).map (fun output ↦ e.symm (output.1, (e phases).2)) = _
  rw [inputPair]
  exact congrArg (fun f ↦ (κ (phases first, phases second)).map f) (funext update)

/-- S-finiteness of the actual all-line update follows from the proved
local phase--time kernel property and its measurable conjugation. -/
theorem isSFiniteKernel_definition73TwoLineRegularUpdateKernel
    {M : RawIncidence} {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (first second : M.Line) (hne : first ≠ second) :
    IsSFiniteKernel (definition73TwoLineRegularUpdateKernel (d := d)
      kind epsilon first second hne) := by
  unfold definition73TwoLineRegularUpdateKernel
  infer_instance

/-- Exact bind/chart conjugation for an arbitrary input measure. Neither
that input nor its image is assumed to factor or to be s-finite. -/
theorem definition73TwoLineRegularUpdateKernel_comp_map
    {M : RawIncidence} {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (first second : M.Line) (hne : first ≠ second)
    (μ : Measure (Definition73LinePhaseConfiguration d M)) :
    (definition73TwoLineRegularUpdateKernel kind epsilon first second hne ∘ₘ μ).map
        (definition73TwoLinePhaseMeasurableEquiv first second hne) =
      definition73ProductUpdateKernel
        ((definition73PhaseTimeRegularContactKernel d kind).comap
          (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
          (measurable_const.prodMk measurable_id)) ∘ₘ
        μ.map (definition73TwoLinePhaseMeasurableEquiv first second hne) := by
  exact map_comp_conjugate (definition73TwoLinePhaseMeasurableEquiv first second hne)
    (definition73ProductUpdateKernel
      ((definition73PhaseTimeRegularContactKernel d kind).comap
        (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
        (measurable_const.prodMk measurable_id))) μ

/-- Actual local C/O updates preserve domination by ordinary ALL-line
reference volume. Only the reference factors; the arbitrary input does not. -/
theorem definition73TwoLineRegularUpdateKernel_comp_le_volume
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (first second : M.Line) (hne : first ≠ second)
    (μ : Measure (Definition73LinePhaseConfiguration d M))
    (input_le : μ ≤ (volume : Measure (Definition73LinePhaseConfiguration d M))) :
    definition73TwoLineRegularUpdateKernel kind epsilon first second hne ∘ₘ μ ≤
      (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
  let e := definition73TwoLinePhaseMeasurableEquiv (d := d) first second hne
  let κ := (definition73PhaseTimeRegularContactKernel d kind).comap
    (fun pair : PhasePoint d × PhasePoint d ↦ (epsilon, pair))
    (measurable_const.prodMk measurable_id)
  let ν : Measure ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d) := volume
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
    infer_instance
  letI : SigmaFinite ν := by
    dsimp only [ν]
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have reference : MeasurePreserving e
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod ν) :=
    measurePreserving_definition73TwoLinePhaseMeasurableEquiv first second hne
  have pair_le : (κ ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.fst ≤
      (volume : Measure (PhasePoint d × PhasePoint d)) := by
    cases kind with
    | C => exact definition73CollisionRegularContactKernel_outgoing_le_volume (d := d) hd he
    | O =>
      exact definition73OverlapRegularContactKernel_outgoing_le (d := d) epsilon
        (volume : Measure (PhasePoint d × PhasePoint d))
  have image_le : μ.map e ≤ (volume : Measure (PhasePoint d × PhasePoint d)).prod ν := by
    calc
      _ ≤ (volume : Measure (Definition73LinePhaseConfiguration d M)).map e :=
        Measure.map_mono input_le e.measurable
      _ = _ := reference.map_eq
  have updated_le := definition73ProductUpdateKernel_comp_le_of_le_prod κ
    (volume : Measure (PhasePoint d × PhasePoint d)) ν pair_le (μ.map e) image_le
  have chart_le :
      (definition73TwoLineRegularUpdateKernel kind epsilon first second hne ∘ₘ μ).map e ≤
        (volume : Measure (PhasePoint d × PhasePoint d)).prod ν := by
    rw [definition73TwoLineRegularUpdateKernel_comp_map]
    exact updated_le
  calc
    _ = ((definition73TwoLineRegularUpdateKernel kind epsilon first second hne ∘ₘ μ).map e).map
        e.symm := e.map_symm_map.symm
    _ ≤ ((volume : Measure (PhasePoint d × PhasePoint d)).prod ν).map e.symm :=
      Measure.map_mono chart_le e.symm.measurable
    _ = _ := (reference.symm e).map_eq

end

end Boltzmann.Molecule
