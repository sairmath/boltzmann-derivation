module

public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope

/-!
# Fixed-root fiber reduction to fixed-size and fixed-rho sub-fibers

Source motivation: Proposition 7.2 and its size/rho bookkeeping on printed
pages 62--63. The finite corrected regular-F fiber injects into its
bounded family of fixed-size/rho sub-fibers, retaining the class and
using a representative's counts. Its cardinality is at most their
finite double sum. Invariance is not needed for this cover; the separate
Definition-7.1 invariance module proves disjointness.

The final theorem is ONLY a conditional consumer of the unproved
NaturalCapUniformCountingStatementF. Its strong dimension-uniform
constant and unrestricted natural-cap quantifiers are unchanged.
No equivalence with the paper's real-scale family, small-epsilon
convention, or Proposition 7.2 is asserted or inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators

noncomputable section

/-- The bounded index set of sizes and `rho` values that can occur. -/
abbrev ExactDefinition320FSizeRhoIndex (parameters : MoleculeData.Definition320Parameters) :=
  Fin (parameters.exactFAtomBound + 1) × Fin (parameters.exactFRhoBound + 1)

/-- A class of the fixed-root fiber, placed in the sub-fiber of the size and
`rho` of its chosen representative. -/
def exactDefinition320FRootFiberToSizeRho
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ)
    (fiber : ExactDefinition320FRootFiber parameters H) :
    Σ index : ExactDefinition320FSizeRhoIndex parameters,
      ExactDefinition320FFixedSizeRhoFiber parameters H index.1.1 index.2.1 :=
  let M := Quotient.out fiber.1
  ⟨(⟨M.1.data.incidence.atomCount,
      Nat.lt_succ_of_le M.2.atomCount_le_exactFAtomBound⟩,
    ⟨M.1.definition71Rho,
      Nat.lt_succ_of_le (LabeledMolecule.definition71Rho_le_exactFRhoBound M.2)⟩),
    ⟨(exactDefinition320FRootFiberEquivDefinition320RootFiber parameters H) fiber,
      ⟨M, Quotient.out_eq fiber.1, rfl, rfl⟩⟩⟩

/-- The placement is injective: it remembers the class. -/
theorem exactDefinition320FRootFiberToSizeRho_injective
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :
    Function.Injective (exactDefinition320FRootFiberToSizeRho parameters H) := by
  intro first second hEq
  have hclass := congrArg (fun indexed :
      Σ index : ExactDefinition320FSizeRhoIndex parameters,
        ExactDefinition320FFixedSizeRhoFiber parameters H index.1.1 index.2.1 =>
      indexed.2.1.1) hEq
  exact Subtype.ext hclass

/-- **B2.4b.**  The fixed-root fiber has at most as many classes as the double
sum of its fixed-size, fixed-`rho` sub-fibers over the bounded index set. -/
theorem nat_card_exactDefinition320FRootFiber_le_sum
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :
    Nat.card (ExactDefinition320FRootFiber parameters H) ≤
      ∑ m : Fin (parameters.exactFAtomBound + 1),
        ∑ r : Fin (parameters.exactFRhoBound + 1),
          Nat.card (ExactDefinition320FFixedSizeRhoFiber parameters H m.1 r.1) := by
  classical
  letI : Finite (Σ index : ExactDefinition320FSizeRhoIndex parameters,
      ExactDefinition320FFixedSizeRhoFiber parameters H index.1.1 index.2.1) :=
    inferInstance
  calc
    Nat.card (ExactDefinition320FRootFiber parameters H)
        ≤ Nat.card (Σ index : ExactDefinition320FSizeRhoIndex parameters,
            ExactDefinition320FFixedSizeRhoFiber parameters H index.1.1 index.2.1) :=
          Nat.card_le_card_of_injective _
            (exactDefinition320FRootFiberToSizeRho_injective parameters H)
    _ = ∑ index : ExactDefinition320FSizeRhoIndex parameters,
          Nat.card (ExactDefinition320FFixedSizeRhoFiber parameters H index.1.1 index.2.1) := by
          rw [Nat.card_sigma]
    _ = ∑ m : Fin (parameters.exactFAtomBound + 1),
          ∑ r : Fin (parameters.exactFRhoBound + 1),
            Nat.card (ExactDefinition320FFixedSizeRhoFiber parameters H m.1 r.1) := by
          rw [Fintype.sum_prod_type]

/-- Conditional consumer of the unchanged uniform natural-cap candidate.
This finite double-sum implication proves neither that candidate nor
the paper-facing Proposition 7.2. -/
theorem nat_card_exactDefinition320FRootFiber_le_of_naturalCapUniformCounting
    (hprop : Proposition72NaturalCapUniformCountingStatementF) (d L : ℕ) :
    ∃ C Cstar : ℕ, ∀ parameters : Proposition325Parameters,
      parameters.scaleDimension = d → parameters.L = L →
      ∀ (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ),
        (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ Cstar →
        (Nat.card (ExactDefinition320FRootFiber (parameters.fParameters ell) H) : ℝ) ≤
          ∑ m : Fin ((parameters.fParameters ell).exactFAtomBound + 1),
            ∑ r : Fin ((parameters.fParameters ell).exactFRhoBound + 1),
              (C : ℝ) ^ m.1 * |Real.log parameters.epsilon| ^ (Cstar * r.1) := by
  obtain ⟨C, hC⟩ := hprop
  obtain ⟨Cstar, hCstar⟩ := hC d L
  refine ⟨C, Cstar, ?_⟩
  intro parameters hd hL ell H hH
  calc
    (Nat.card (ExactDefinition320FRootFiber (parameters.fParameters ell) H) : ℝ)
        ≤ ((∑ m : Fin ((parameters.fParameters ell).exactFAtomBound + 1),
            ∑ r : Fin ((parameters.fParameters ell).exactFRhoBound + 1),
              Nat.card (ExactDefinition320FFixedSizeRhoFiber
                (parameters.fParameters ell) H m.1 r.1) : ℕ) : ℝ) := by
          exact_mod_cast nat_card_exactDefinition320FRootFiber_le_sum
            (parameters.fParameters ell) H
    _ = ∑ m : Fin ((parameters.fParameters ell).exactFAtomBound + 1),
          ∑ r : Fin ((parameters.fParameters ell).exactFRhoBound + 1),
            (Nat.card (ExactDefinition320FFixedSizeRhoFiber
              (parameters.fParameters ell) H m.1 r.1) : ℝ) := by
          push_cast
          rfl
    _ ≤ ∑ m : Fin ((parameters.fParameters ell).exactFAtomBound + 1),
          ∑ r : Fin ((parameters.fParameters ell).exactFRhoBound + 1),
            (C : ℝ) ^ m.1 * |Real.log parameters.epsilon| ^ (Cstar * r.1) := by
          apply Finset.sum_le_sum
          intro m _
          apply Finset.sum_le_sum
          intro r _
          exact (hCstar parameters hd hL ell H m.1 r.1 hH).2

end

end Boltzmann.Molecule
