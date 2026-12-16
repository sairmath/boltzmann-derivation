module

public import Boltzmann.HardSphere.PenroseOperatorBridge

/-!
# Nonnegative series through the unsigned associated operator

The unsigned operator in equation (5.32) is a concrete sum over prescribed-
flow preimages, rather than an arbitrary algebraic linear endomorphism.  This
file proves the order-continuity property needed after equation (5.38): a
pointwise nonnegative function series with a genuine pointwise sum may be
passed through that unsigned operator at every output configuration.

The proof forms the nonnegative double series indexed by the tail-series
index and the prescribed-flow preimage.  Universal preimage summability from
the associated-transport realization controls the iterated sum in the
preimage-first order, after which nonnegative product summability justifies
exchanging the two sums.  No continuity of an arbitrary `Module.End` and no
additional analytic boundary are assumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

namespace Definition57AssociatedTransportRealization

variable {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- A pointwise nonnegative series with a genuine pointwise sum is preserved
by the concrete unsigned associated-transport operator.

This conclusion is special to the explicit preimage-sum realization.  It
does not assert that an arbitrary algebraic linear endomorphism commutes with
infinite sums. -/
theorem unsignedOperator_hasSum_of_nonnegative
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (terms : ℕ → Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount))
    (sum : Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount))
    (terms_nonnegative : ∀ index configuration,
      0 ≤ terms index configuration)
    (pointwise_hasSum : ∀ configuration,
      HasSum (fun index : ℕ ↦ terms index configuration)
        (sum configuration))
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    HasSum
      (fun index : ℕ ↦ realization.unsignedOperator (terms index) output)
      (realization.unsignedOperator sum output) := by
  let Fiber := ModifiedFlowPreimage realization.flow.dynamics.realization
    (associatedTransportTime M.molecule.data tau.1) output
  let indicator : Fiber → ℝ := fun input ↦
    moleculeReductionIndicator realization.flow realization.reducesToM
      input.1
  let doubleTerm : Fiber × ℕ → ℝ := fun pair ↦
    indicator pair.1 * terms pair.2 pair.1.1

  have indicator_nonnegative : ∀ input : Fiber, 0 ≤ indicator input := by
    intro input
    rcases moleculeReductionIndicator_mem_zero_one realization.flow
        realization.reducesToM input.1 with hzero | hone
    · simp [indicator, hzero]
    · simp [indicator, hone]

  have doubleTerm_nonnegative : ∀ pair : Fiber × ℕ,
      0 ≤ doubleTerm pair := by
    intro pair
    exact mul_nonneg (indicator_nonnegative pair.1)
      (terms_nonnegative pair.2 pair.1.1)

  have fiberwise_hasSum : ∀ input : Fiber,
      HasSum (fun index : ℕ ↦ doubleTerm (input, index))
        (indicator input * sum input.1) := by
    intro input
    exact (pointwise_hasSum input.1).mul_left (indicator input)

  have fiberwise_summable : ∀ input : Fiber,
      Summable (fun index : ℕ ↦ doubleTerm (input, index)) :=
    fun input ↦ (fiberwise_hasSum input).summable

  have summed_fibers_summable : Summable (fun input : Fiber ↦
      ∑' index : ℕ, doubleTerm (input, index)) := by
    have raw : Summable (fun input : Fiber ↦
        indicator input * sum input.1) := by
      simpa only [Fiber, indicator, moleculeIndicatorOperator] using
        (realization.associatedSummable sum output)
    exact raw.congr fun input ↦ (fiberwise_hasSum input).tsum_eq.symm

  have double_summable : Summable doubleTerm :=
    (summable_prod_of_nonneg doubleTerm_nonnegative).2
      ⟨fiberwise_summable, summed_fibers_summable⟩

  have unsigned_eq_fiber_tsum : ∀ input,
      realization.unsignedOperator input output =
        ∑' preimage : Fiber, indicator preimage * input preimage.1 := by
    intro input
    rw [realization.unsignedOperator_eq_absoluteAssociatedTransportOperator]
    simpa only [Fiber, indicator] using
      absoluteAssociatedTransportOperator_eq_tsum realization.flow
        realization.reducesToM tau input
        (realization.associatedSummable input) output

  have index_first_summable : Summable (fun index : ℕ ↦
      ∑' input : Fiber, doubleTerm (input, index)) := by
    have swapped : Summable (fun pair : ℕ × Fiber ↦
        doubleTerm pair.swap) := double_summable.prod_symm
    exact ((summable_prod_of_nonneg fun pair : ℕ × Fiber ↦
      doubleTerm_nonnegative pair.swap).1 swapped).2

  have mapped_summable : Summable (fun index : ℕ ↦
      realization.unsignedOperator (terms index) output) := by
    exact index_first_summable.congr fun index ↦
      (unsigned_eq_fiber_tsum (terms index)).symm

  have mapped_tsum_eq :
      (∑' index : ℕ,
          realization.unsignedOperator (terms index) output) =
        realization.unsignedOperator sum output := by
    calc
      (∑' index : ℕ,
          realization.unsignedOperator (terms index) output) =
          ∑' index : ℕ, ∑' input : Fiber,
            doubleTerm (input, index) := by
        apply tsum_congr
        intro index
        exact unsigned_eq_fiber_tsum (terms index)
      _ = ∑' input : Fiber, ∑' index : ℕ,
          doubleTerm (input, index) := by
        exact double_summable.tsum_comm
      _ = ∑' input : Fiber, indicator input * sum input.1 := by
        apply tsum_congr
        intro input
        exact (fiberwise_hasSum input).tsum_eq
      _ = realization.unsignedOperator sum output :=
        (unsigned_eq_fiber_tsum sum).symm

  rw [← mapped_tsum_eq]
  exact mapped_summable.hasSum

end Definition57AssociatedTransportRealization

end

end Boltzmann.HardSphere
