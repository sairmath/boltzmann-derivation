module

public import Boltzmann.Molecule.ActualCollisionWordInverseVolume
public import Boltzmann.Molecule.ActualCollisionWordFiberTransfer
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral laws for the genuine source-restricted collision-word fiber sum

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188,
especially the single-branch step of (A.1)--(A.2). This module combines
the proved exact original source-restricted preimage-sum representation
with the SAME actual inverse word's restricted-volume identity.
No inverse formula, support measurability or summability is assumed.

Measurable inputs give a measurable branch transfer. Real integrability
is exactly integrability on the original word source. Its integral equals
the source integral; that formula alone uses the usual nonintegrable-zero
Bochner convention. For an integrable source input, integrability of the
transfer and equality of the true absolute-value integrals are both proved.

This is a fixed genuine collision-word branch, not a disjoint chronological
partition or coverage theorem for a selected flow. It does not establish
a global raw PAPER or associated transport L1 law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- The exact source-restricted fiber transfer is measurable when its input
is measurable. Measurability of the actual word target is proved, not supplied. -/
theorem measurable_tsum_definition73ActualCollisionWordFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ) (hf : Measurable f) :
    Measurable (fun output =>
      ∑' initial : Definition73ActualCollisionWordFiber he word output, f initial.1) := by
  simp_rw [tsum_definition73ActualCollisionWordFiber_eq_inverseIndicator]
  have data := definition73ActualCollisionWordBranch_measurableData (d := d) he word
  exact (hf.comp data.2.1).indicator data.2.2.2

/-- Integrability of the exact branch preimage sum is equivalent to
integrability of the input on the original source, with no extra premise. -/
theorem integrable_tsum_definition73ActualCollisionWordFiber_iff
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ) :
    Integrable (fun output =>
      ∑' initial : Definition73ActualCollisionWordFiber he word output, f initial.1) ↔
      IntegrableOn f (definition73ActualCollisionWordBranch he word).source := by
  simp_rw [tsum_definition73ActualCollisionWordFiber_eq_inverseIndicator]
  rw [integrable_indicator_iff
    (definition73ActualCollisionWordBranch_measurableData (d := d) he word).2.2.2]
  exact integrableOn_definition73ActualCollisionWordBranch_symm_iff hd he word f

/-- Exact real branch integral formula. Nonintegrable inputs retain the
standard zero convention; the preceding equivalence separately controls
when this is an equality of integrable functions. -/
theorem integral_tsum_definition73ActualCollisionWordFiber
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ) :
    (∫ output, ∑' initial : Definition73ActualCollisionWordFiber he word output,
      f initial.1) =
      ∫ initial in (definition73ActualCollisionWordBranch he word).source, f initial := by
  simp_rw [tsum_definition73ActualCollisionWordFiber_eq_inverseIndicator]
  rw [integral_indicator
    (definition73ActualCollisionWordBranch_measurableData (d := d) he word).2.2.2]
  exact integral_definition73ActualCollisionWordBranch_symm hd he word f

/-- A branch fiber has at most one point, so absolute value commutes with
its actual sum. This is not inferred for a multi-branch aggregate sum. -/
theorem abs_tsum_definition73ActualCollisionWordFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ)
    (output : Definition73LinePhaseConfiguration d M) :
    |∑' initial : Definition73ActualCollisionWordFiber he word output, f initial.1| =
      ∑' initial : Definition73ActualCollisionWordFiber he word output, |f initial.1| := by
  rw [tsum_definition73ActualCollisionWordFiber_eq_inverseIndicator he word f output,
    tsum_definition73ActualCollisionWordFiber_eq_inverseIndicator
      he word (fun initial => |f initial|) output]
  by_cases member : output ∈ (definition73ActualCollisionWordBranch he word).target
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, abs_zero]

/-- An input integrable on the genuine branch source has an integrable
actual fiber transfer with exactly the same absolute integral. This is
the single-branch L1 identity, with no assertion about a full-flow partition. -/
theorem integrable_and_integral_abs_tsum_definition73ActualCollisionWordFiber
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ)
    (hf : IntegrableOn f (definition73ActualCollisionWordBranch he word).source) :
    Integrable (fun output =>
      ∑' initial : Definition73ActualCollisionWordFiber he word output, f initial.1) ∧
      (∫ output, |∑' initial : Definition73ActualCollisionWordFiber he word output,
        f initial.1|) =
        ∫ initial in (definition73ActualCollisionWordBranch he word).source, |f initial| := by
  refine ⟨(integrable_tsum_definition73ActualCollisionWordFiber_iff hd he word f).mpr hf, ?_⟩
  simp_rw [abs_tsum_definition73ActualCollisionWordFiber]
  exact integral_tsum_definition73ActualCollisionWordFiber hd he word (fun initial => |f initial|)

end

end Boltzmann.Molecule
