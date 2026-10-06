module

public import Boltzmann.Molecule.Cutting.ToyLayerChainExactF
public import Boltzmann.Molecule.Cutting.ToyLayerEntryComplete

/-!
# The exact finite chain family lacks counted-line upper atom coverage

The original chain has fewer actual paired cross bonds than its actual
`v*` count. The proved entry theorem therefore rules out upper atom coverage
for all its counted lines. The same labeled chain satisfies the existing
exact finite F representative predicate for parameters chosen separately
for each positive `n`.

The quantifiers remain `forall n, exists parameters`. This does not supply
one parameter tuple for the whole family, a phase-space Good33 certificate,
or a counterexample to the full physical proposition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

/-- Actual upper atom coverage of every counted original line fails on
the same chain whose literal paired-bond and connection counts were proved
earlier. This follows from the genuine entry-route/count theorem. -/
theorem counted_upper_atom_coverage_fails (n : ℕ) (hn : 0 < n) :
    ¬ (∀ line ∈ (layers n).toyConnectedCrossings (orientation n)
        ((layers n).toyConnectionAtoms bounds.bottom bounds.top)
        ((layers n).linesCrossingAt bounds.bottom),
      ∃ atom : (raw n).AtomIn ((layers n).toyUpperAtoms bounds.bottom bounds.top),
        (raw n).AtomOnLine atom.1 line) := by
  intro hcoverage
  have hcount := (layers n).toyPairedCrossBonds_count_of_upper_atom_coverage
    (layerWellFormed n) (linePathWellFormed n hn) (orientation n)
    bounds.bottom bounds.bottom bounds.top (by change 1 < 2; omega)
    (no_exceptional n) (layer_forest n bounds.bottom) hcoverage
  exact (Nat.not_le_of_lt (paired_count_lt_v n hn)) hcount

/-- For each positive size there are finite exact-F parameters for this
very labeled chain, while its counted-line upper atom coverage still fails.
The parameters may depend on `n`; no common tuple or physical realization
is asserted. -/
theorem exactF_parameters_without_upper_atom_coverage :
    ∀ (n : ℕ) (hn : 0 < n),
      ∃ parameters : MoleculeData.Definition320Parameters,
        MoleculeData.ExactIsFRepresentative parameters (labeled n hn) ∧
        ¬ (∀ line ∈ (layers n).toyConnectedCrossings (orientation n)
            ((layers n).toyConnectionAtoms bounds.bottom bounds.top)
            ((layers n).linesCrossingAt bounds.bottom),
          ∃ atom : (raw n).AtomIn ((layers n).toyUpperAtoms bounds.bottom bounds.top),
            (raw n).AtomOnLine atom.1 line) := by
  intro n hn
  obtain ⟨parameters, hparameters⟩ := exactF_parameters_exist n hn
  exact ⟨parameters, hparameters, counted_upper_atom_coverage_fails n hn⟩

end
end Boltzmann.Molecule.ToyLayerChainFixture
