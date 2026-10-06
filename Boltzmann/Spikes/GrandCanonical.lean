module

public import Boltzmann.Basic.PhaseSpace

/-!
# M0 spike: grand-canonical indexing

This structure tests a labeled, particle-number-indexed density family. The
normalization and scaling formulas from (1.6)-(1.11) are not frozen here.
-/

@[expose] public section

namespace Boltzmann.Spikes

open scoped ENNReal

structure GrandCanonicalPrototype (d : ℕ) where
  density : ∀ N : ℕ, Boltzmann.Configuration d N → ℝ≥0∞
  permutation_invariant :
    ∀ (N : ℕ) (σ : Equiv.Perm (Fin N)) (z : Boltzmann.Configuration d N),
      density N (fun i => z (σ i)) = density N z
  partitionFunction : ℝ≥0∞
  partitionFunction_ne_zero : partitionFunction ≠ 0
  partitionFunction_ne_top : partitionFunction ≠ ⊤

end Boltzmann.Spikes
