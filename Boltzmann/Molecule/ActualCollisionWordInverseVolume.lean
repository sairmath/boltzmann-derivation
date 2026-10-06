module

public import Boltzmann.Molecule.ActualCollisionWordBranch
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Exact inverse change of variables on genuine finite collision words

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188,
especially the fixed-branch inverse change of variables in (A.1)--(A.2).
For a fixed actual collision word, the forward map already preserves
ordinary ALL-line volume restricted to its exact source and target.
Pushing that equality through the SAME partial-equivalence inverse and
using its left inverse only ON the source proves inverse preservation.
The totalized functions need not be globally injective or inverse.

The resulting formulas use the literal word target/source and retain
every original line and complementary coordinate. Real integrability is
equivalent in both directions without an extra measurability premise,
because both restricted maps preserve measure and their composition is
the identity almost everywhere on the actual source. The real Bochner
formula is also stated for nonintegrable inputs, where both integrals
have the standard zero value; it asserts no integrability in that case.

No selected-flow partition, chronology, branch disjointness or flow
measurability is constructed. In particular these fixed-word formulas
are not the global integral-preservation claim in (A.2), nor an L1 law
for an associated or raw PAPER transport operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal inverse of a genuine finite collision word preserves
ordinary all-line volume from its EXACT target back to its EXACT source.
Only the partial inverse law on the source is used. -/
theorem measurePreserving_definition73ActualCollisionWordBranch_symm_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurePreserving (definition73ActualCollisionWordBranch (d := d) he word).symm
      (volume.restrict (definition73ActualCollisionWordBranch (d := d) he word).target)
      (volume.restrict (definition73ActualCollisionWordBranch (d := d) he word).source) := by
  let branch := definition73ActualCollisionWordBranch (d := d) he word
  have measurableData := definition73ActualCollisionWordBranch_measurableData (d := d) he word
  have forward := measurePreserving_definition73ActualCollisionWordBranch_restrict hd he word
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
theorem lintegral_definition73ActualCollisionWordBranch_symm
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ output in (definition73ActualCollisionWordBranch he word).target,
      f ((definition73ActualCollisionWordBranch he word).symm output)) =
      ∫⁻ initial in (definition73ActualCollisionWordBranch he word).source, f initial :=
  (measurePreserving_definition73ActualCollisionWordBranch_symm_restrict
    hd he word).lintegral_comp hf

/-- Real integrability on the actual target after the inverse word is
equivalent to real integrability on its source. No global injectivity or
separate measurability hypothesis on the test function is imposed. -/
theorem integrableOn_definition73ActualCollisionWordBranch_symm_iff
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ) :
    IntegrableOn
        (fun output => f ((definition73ActualCollisionWordBranch he word).symm output))
        (definition73ActualCollisionWordBranch he word).target ↔
      IntegrableOn f (definition73ActualCollisionWordBranch he word).source := by
  let branch := definition73ActualCollisionWordBranch (d := d) he word
  have forward := measurePreserving_definition73ActualCollisionWordBranch_restrict hd he word
  have inverse := measurePreserving_definition73ActualCollisionWordBranch_symm_restrict
    hd he word
  change Integrable (f ∘ branch.symm) (volume.restrict branch.target) ↔
    Integrable f (volume.restrict branch.source)
  constructor
  · intro pulled
    have twice := forward.integrable_comp_of_integrable pulled
    apply twice.congr
    filter_upwards
      [ae_restrict_mem (definition73ActualCollisionWordBranch_measurableData
        (d := d) he word).2.2.1] with initial member
    exact congrArg f (branch.left_inv member)
  · intro original
    exact inverse.integrable_comp_of_integrable original

/-- Exact real Bochner change of variables for the same actual inverse
word. For nonintegrable inputs both sides are zero by the standard Bochner
definition; integrability itself is characterized by the preceding theorem. -/
theorem integral_definition73ActualCollisionWordBranch_symm
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ) :
    (∫ output in (definition73ActualCollisionWordBranch he word).target,
      f ((definition73ActualCollisionWordBranch he word).symm output)) =
      ∫ initial in (definition73ActualCollisionWordBranch he word).source, f initial := by
  by_cases integrable : IntegrableOn f (definition73ActualCollisionWordBranch he word).source
  · have inverse := measurePreserving_definition73ActualCollisionWordBranch_symm_restrict
      hd he word
    have measurable : AEStronglyMeasurable f
        ((volume.restrict (definition73ActualCollisionWordBranch he word).target).map
          (definition73ActualCollisionWordBranch he word).symm) := by
      rw [inverse.map_eq]
      exact integrable.aestronglyMeasurable
    have formula := integral_map inverse.measurable.aemeasurable measurable
    rw [inverse.map_eq] at formula
    exact formula.symm
  · have inverseNotIntegrable : ¬ IntegrableOn
        (fun output => f ((definition73ActualCollisionWordBranch he word).symm output))
        (definition73ActualCollisionWordBranch he word).target := by
      intro pulled
      exact integrable
        ((integrableOn_definition73ActualCollisionWordBranch_symm_iff hd he word f).mp pulled)
    rw [integral_undef inverseNotIntegrable, integral_undef integrable]

end

end Boltzmann.Molecule
