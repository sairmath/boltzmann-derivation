module

public import Boltzmann.Molecule.GoodDomainBranchFiberEquivalence
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Exact source-fiber transfer for a genuine partial equivalence

Locked source: arXiv:2408.07818v3, equation (3.4) and Appendix A
(A.1), printed pages 30 and 187. This utility retains the literal
original input carrier of `PartialEquivSourceFiber`: an input belongs
to the genuine branch source and has the stated actual branch output.

Its already proved subsingleton property gives a finite fiber, hence a
summable real-valued series for EVERY density on this ONE branch fiber.
The sum is exactly the genuine target indicator evaluated at the SAME
partial inverse. No global injectivity of the totalized map, finite or
summable combined flow fiber, measurable partition, or integral law is
assumed or inferred here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set

noncomputable section

variable {α β : Type*}

/-- The exact source-restricted branch fiber is finite by its existing
subsingleton theorem, irrespective of the unrestricted preimage. -/
theorem finite_partialEquivSourceFiber (branch : PartialEquiv α β) (output : β) :
    Finite (PartialEquivSourceFiber branch output) := by
  letI := subsingleton_partialEquivSourceFiber branch output
  infer_instance

/-- Genuine target membership is precisely existence of a source-fiber
point; the actual partial inverse supplies that point. -/
theorem partialEquivSourceFiber_nonempty_iff
    (branch : PartialEquiv α β) (output : β) :
    Nonempty (PartialEquivSourceFiber branch output) ↔ output ∈ branch.target := by
  constructor
  · rintro ⟨initial⟩
    exact initial.property.2 ▸ branch.map_source initial.property.1
  · intro member
    exact ⟨⟨branch.symm output, branch.map_target member, branch.right_inv member⟩⟩

/-- Every actual source-fiber input is literally the same partial-inverse
input, not a normalized or relabeled representative. -/
theorem partialEquivSourceFiber_val_eq_symm
    (branch : PartialEquiv α β) (output : β)
    (initial : PartialEquivSourceFiber branch output) :
    initial.1 = branch.symm output := by
  calc
    initial.1 = branch.symm (branch initial.1) :=
      (branch.left_inv initial.property.1).symm
    _ = branch.symm output := congrArg branch.symm initial.property.2

/-- Arbitrary real densities are summable on this single exact branch
fiber. This makes no summability claim for a sigma of many branches. -/
theorem summable_partialEquivSourceFiber
    (branch : PartialEquiv α β) (f : α → ℝ) (output : β) :
    Summable (fun initial : PartialEquivSourceFiber branch output => f initial.1) := by
  letI := finite_partialEquivSourceFiber branch output
  exact Summable.of_finite

/-- The exact source-fiber sum equals the genuine target indicator of
evaluation at the same partial inverse, for every real density. -/
theorem tsum_partialEquivSourceFiber_eq_inverseIndicator
    (branch : PartialEquiv α β) (f : α → ℝ) (output : β) :
    (∑' initial : PartialEquivSourceFiber branch output, f initial.1) =
      branch.target.indicator (fun final => f (branch.symm final)) output := by
  by_cases member : output ∈ branch.target
  · rw [Set.indicator_of_mem member]
    letI := subsingleton_partialEquivSourceFiber branch output
    let initial : PartialEquivSourceFiber branch output :=
      ⟨branch.symm output, branch.map_target member, branch.right_inv member⟩
    exact (hasSum_single
      (f := fun point : PartialEquivSourceFiber branch output => f point.1) initial
      (fun other different => (different (Subsingleton.elim other initial)).elim)).tsum_eq
  · rw [Set.indicator_of_notMem member]
    letI : IsEmpty (PartialEquivSourceFiber branch output) :=
      ⟨fun initial => member ((partialEquivSourceFiber_nonempty_iff branch output).mp
        ⟨initial⟩)⟩
    exact tsum_empty

end

end Boltzmann.Molecule
