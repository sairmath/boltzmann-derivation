module

public import Boltzmann.Molecule.PhysicalCollisionWordBranch
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Physical inverse-word volume and exact inverse-indicator integrals

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188.
The actual physical word branch retains the SAME original particle/line
labeling and the separate initial and query clocks. Its exact physical
source and target are the already proved chart preimages. The inverse
preserves these restricted physical volumes; no global inverse of the
off-domain totalization is asserted.

Integrability and the integral of the target-indicator inverse transfer
are identified with the literal physical source integral. Nonintegrable
Bochner-zero conventions are distinguished from the integrability theorem.
These identities supply analytic control of individual physical branches,
not a disjoint selected-flow partition, source-rule compatibility, or a
global associated or raw PAPER L1 transport law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal inverse of a genuine finite collision word preserves
ordinary physical volume from its EXACT target back to its EXACT source.
Only the partial inverse law on the source is used. -/
theorem measurePreserving_definition73PhysicalCollisionWordBranch_symm_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurePreserving (definition73PhysicalCollisionWordBranch (d := d) he labels initialClock queryClock word).symm
      (volume.restrict (definition73PhysicalCollisionWordBranch (d := d) he labels initialClock queryClock word).target)
      (volume.restrict (definition73PhysicalCollisionWordBranch (d := d) he labels initialClock queryClock word).source) := by
  let branch := definition73PhysicalCollisionWordBranch (d := d) he labels initialClock queryClock word
  have measurableData := definition73PhysicalCollisionWordBranch_measurableData (d := d) he labels initialClock queryClock word
  have forward := measurePreserving_definition73PhysicalCollisionWordBranch_restrict hd he labels initialClock queryClock word
  refine ⟨measurableData.2.1, ?_⟩
  change (volume.restrict branch.target).map branch.symm = volume.restrict branch.source
  rw [← forward.map_eq, Measure.map_map measurableData.2.1 measurableData.1]
  calc
    (volume.restrict branch.source).map (branch.symm ∘ branch) =
        (volume.restrict branch.source).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem measurableData.2.2.1] with initial member
      exact branch.left_inv member
    _ = volume.restrict branch.source := Measure.map_id

/-- The actual inverse-word change of variables for a measurable
nonnegative test, on the literal original target and source measures. -/
theorem lintegral_definition73PhysicalCollisionWordBranch_symm
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Configuration d M.lineCount → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ output in (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target,
      f ((definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).symm output)) =
      ∫⁻ initial in (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).source, f initial :=
  (measurePreserving_definition73PhysicalCollisionWordBranch_symm_restrict
    hd he labels initialClock queryClock word).lintegral_comp hf

/-- Real integrability on the actual target after the inverse word is
equivalent to real integrability on its source. No global injectivity or
separate measurability hypothesis on the test function is imposed. -/
theorem integrableOn_definition73PhysicalCollisionWordBranch_symm_iff
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Configuration d M.lineCount → ℝ) :
    IntegrableOn
        (fun output => f ((definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).symm output))
        (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target ↔
      IntegrableOn f (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).source := by
  let branch := definition73PhysicalCollisionWordBranch (d := d) he labels initialClock queryClock word
  have forward := measurePreserving_definition73PhysicalCollisionWordBranch_restrict hd he labels initialClock queryClock word
  have inverse := measurePreserving_definition73PhysicalCollisionWordBranch_symm_restrict
    hd he labels initialClock queryClock word
  change Integrable (f ∘ branch.symm) (volume.restrict branch.target) ↔
    Integrable f (volume.restrict branch.source)
  constructor
  · intro pulled
    have twice := forward.integrable_comp_of_integrable pulled
    apply twice.congr
    filter_upwards
      [ae_restrict_mem (definition73PhysicalCollisionWordBranch_measurableData
        (d := d) he labels initialClock queryClock word).2.2.1] with initial member
    exact congrArg f (branch.left_inv member)
  · intro original
    exact inverse.integrable_comp_of_integrable original

/-- Exact real Bochner change of variables for the same actual inverse
word. For nonintegrable inputs both sides are zero by the standard Bochner
definition; integrability itself is characterized by the preceding theorem. -/
theorem integral_definition73PhysicalCollisionWordBranch_symm
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Configuration d M.lineCount → ℝ) :
    (∫ output in (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target,
      f ((definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).symm output)) =
      ∫ initial in (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).source, f initial := by
  by_cases integrable : IntegrableOn f (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).source
  · have inverse := measurePreserving_definition73PhysicalCollisionWordBranch_symm_restrict
      hd he labels initialClock queryClock word
    have measurable : AEStronglyMeasurable f
        ((volume.restrict (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target).map
          (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).symm) := by
      rw [inverse.map_eq]
      exact integrable.aestronglyMeasurable
    have formula := integral_map inverse.measurable.aemeasurable measurable
    rw [inverse.map_eq] at formula
    exact formula.symm
  · have inverseNotIntegrable : ¬ IntegrableOn
        (fun output => f ((definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).symm output))
        (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target := by
      intro pulled
      exact integrable
        ((integrableOn_definition73PhysicalCollisionWordBranch_symm_iff hd he labels initialClock queryClock word f).mp pulled)
    rw [integral_undef inverseNotIntegrable, integral_undef integrable]

/-- Integrability of the full physical target-indicator inverse transfer
is exactly input integrability on the same physical branch source. -/
theorem integrable_definition73PhysicalCollisionWordBranch_inverseIndicator_iff
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Configuration d M.lineCount → ℝ) :
    Integrable ((definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target.indicator
      (fun output => f ((definition73PhysicalCollisionWordBranch
        he labels initialClock queryClock word).symm output))) ↔
      IntegrableOn f
        (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).source := by
  rw [integrable_indicator_iff
    (definition73PhysicalCollisionWordBranch_measurableData
      (d := d) he labels initialClock queryClock word).2.2.2]
  exact integrableOn_definition73PhysicalCollisionWordBranch_symm_iff
    hd he labels initialClock queryClock word f

/-- Exact integral of the physical inverse transfer extended by zero off
its genuine target. Integrability itself is not inferred from this formula. -/
theorem integral_definition73PhysicalCollisionWordBranch_inverseIndicator
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Configuration d M.lineCount → ℝ) :
    (∫ output,
      (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target.indicator
        (fun final => f ((definition73PhysicalCollisionWordBranch
          he labels initialClock queryClock word).symm final)) output) =
      ∫ initial in (definition73PhysicalCollisionWordBranch
        he labels initialClock queryClock word).source, f initial := by
  rw [integral_indicator
    (definition73PhysicalCollisionWordBranch_measurableData
      (d := d) he labels initialClock queryClock word).2.2.2]
  exact integral_definition73PhysicalCollisionWordBranch_symm
    hd he labels initialClock queryClock word f

end

end Boltzmann.Molecule
