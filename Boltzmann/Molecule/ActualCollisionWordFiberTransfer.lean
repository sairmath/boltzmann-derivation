module

public import Boltzmann.Molecule.ActualCollisionWordBranch
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Exact restricted fibers of actual collision words

Locked source: arXiv:2408.07818v3, equation (3.4), Remark 3.24(1),
Definition 7.3 and Appendix A, printed pages 30, 33, 64 and 187.
For one fixed actual collision word, the preimage carrier consists of
the ORIGINAL full line configurations in its genuine partial-equivalence
source whose literal word output is the supplied configuration.

This restricted fiber is empty or a singleton. Every real-valued fiber
series is therefore summable, and its exact sum is the original target
indicator multiplied by evaluation at the SAME word inverse. This is an
explicit bridge between preimage transfer and inverse branch transfer.

No global injectivity of the totalized word map is claimed. No physical
flow fiber, measurable support, chronological partition, or chosen-flow
coverage is substituted for this literal restricted branch fiber. All
original line coordinates, including untouched complements, are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set

noncomputable section

/-- Literal preimages in the actual source of a fixed original-line
collision word. The source condition is part of the carrier, not omitted. -/
def Definition73ActualCollisionWordFiber {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (output : Definition73LinePhaseConfiguration d M) :=
  {initial : Definition73LinePhaseConfiguration d M //
    initial ∈ (definition73ActualCollisionWordBranch he word).source ∧
      definition73ActualCollisionWordBranch he word initial = output}

/-- Only source-restricted injectivity is used to identify actual fiber
elements; no injectivity of the off-source totalization is assumed. -/
theorem subsingleton_definition73ActualCollisionWordFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (output : Definition73LinePhaseConfiguration d M) :
    Subsingleton (Definition73ActualCollisionWordFiber he word output) := by
  refine ⟨?_⟩
  intro first second
  apply Subtype.ext
  exact (definition73ActualCollisionWordBranch he word).injOn
    first.property.1 second.property.1 (first.property.2.trans second.property.2.symm)

/-- The restricted fiber is finite even when the unrestricted preimage
of the totalized branch map has additional points. -/
theorem finite_definition73ActualCollisionWordFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (output : Definition73LinePhaseConfiguration d M) :
    Finite (Definition73ActualCollisionWordFiber he word output) := by
  letI := subsingleton_definition73ActualCollisionWordFiber he word output
  infer_instance

/-- The actual target condition is equivalent to existence of an actual
source-restricted preimage, with the inverse furnishing that preimage. -/
theorem definition73ActualCollisionWordFiber_nonempty_iff
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (output : Definition73LinePhaseConfiguration d M) :
    Nonempty (Definition73ActualCollisionWordFiber he word output) ↔
      output ∈ (definition73ActualCollisionWordBranch he word).target := by
  constructor
  · rintro ⟨initial⟩
    exact initial.property.2 ▸
      (definition73ActualCollisionWordBranch he word).map_source initial.property.1
  · intro member
    exact ⟨⟨(definition73ActualCollisionWordBranch he word).symm output,
      (definition73ActualCollisionWordBranch he word).map_target member,
      (definition73ActualCollisionWordBranch he word).right_inv member⟩⟩

/-- Every real-valued density has an automatically summable series on
this exact fiber. No analytic or support-measurability premise is needed. -/
theorem summable_definition73ActualCollisionWordFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ)
    (output : Definition73LinePhaseConfiguration d M) :
    Summable (fun initial : Definition73ActualCollisionWordFiber he word output =>
      f initial.1) := by
  letI := finite_definition73ActualCollisionWordFiber he word output
  exact Summable.of_finite

/-- Exact branch-transfer formula on the original all-line carrier:
the actual restricted preimage sum is zero off the genuine target, and
equals the density at the SAME partial inverse on that target. -/
theorem tsum_definition73ActualCollisionWordFiber_eq_inverseIndicator
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (f : Definition73LinePhaseConfiguration d M → ℝ)
    (output : Definition73LinePhaseConfiguration d M) :
    (∑' initial : Definition73ActualCollisionWordFiber he word output, f initial.1) =
      (definition73ActualCollisionWordBranch he word).target.indicator
        (fun final => f ((definition73ActualCollisionWordBranch he word).symm final)) output := by
  by_cases member : output ∈ (definition73ActualCollisionWordBranch he word).target
  · rw [Set.indicator_of_mem member]
    letI := subsingleton_definition73ActualCollisionWordFiber he word output
    let initial : Definition73ActualCollisionWordFiber he word output :=
      ⟨(definition73ActualCollisionWordBranch he word).symm output,
        (definition73ActualCollisionWordBranch he word).map_target member,
        (definition73ActualCollisionWordBranch he word).right_inv member⟩
    exact (hasSum_single
      (f := fun point : Definition73ActualCollisionWordFiber he word output => f point.1) initial
      (fun other different => (different (Subsingleton.elim other initial)).elim)).tsum_eq
  · rw [Set.indicator_of_notMem member]
    letI : IsEmpty (Definition73ActualCollisionWordFiber he word output) :=
      ⟨fun initial => member
        ((definition73ActualCollisionWordFiber_nonempty_iff he word output).mp ⟨initial⟩)⟩
    exact tsum_empty

end

end Boltzmann.Molecule
