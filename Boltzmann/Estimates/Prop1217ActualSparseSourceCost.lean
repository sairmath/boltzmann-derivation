module

public import Boltzmann.Estimates.Prop1217ActualSparseFarSplitting

/-!
# Sparse actual output cost paid by original atom counts

The actual output atom reader injects into the original atoms. Its genuine
well-formed arity gives exactly four ports per atom, and the starting set
cannot exceed the output atom carrier. Consequently the bounded-slot code
base is at most 1920 times the seventh power of the original atom count,
plus one. This is a proved carrier bound, not an assumed splitting cost.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- The original actual output atom reader and arity laws bound the
complete sparse-code base by a polynomial in the unchanged source atoms. -/
theorem q1217_actual_sparse_output_base_cost (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (T : (generalCutOutputData data wf selection side).incidence.proposition1217Tally) :
    T.start.card * (30 * (generalCutOutputData data wf selection side).incidence.atomCount ^ 3 *
      (generalCutOutputData data wf selection side).incidence.portCount ^ 3) + 1 ≤
        1920 * data.incidence.atomCount ^ 7 + 1 := by
  let output := generalCutOutputData data wf selection side
  have wfOutput := generalCutOutputData_wellFormed data wf selection side
  have atoms : output.incidence.atomCount ≤ data.incidence.atomCount := by
    simpa only [Identity.card] using Fintype.card_le_of_injective
      (fun atom => (generalCutOutputAtomEquiv data wf selection side atom).val)
      (fun first second equal => (generalCutOutputAtomEquiv data wf selection side).injective (Subtype.ext equal))
  have starts : T.start.card ≤ data.incidence.atomCount := by
    have bound : T.start.card ≤ output.incidence.atomCount := by
      simpa only [Finset.card_univ, Identity.card] using Finset.card_le_card (Finset.subset_univ T.start)
    exact bound.trans atoms
  have ports : output.incidence.portCount ≤ 4 * data.incidence.atomCount := by
    rw [output.incidence.portCount_eq_four_mul_atomCount wfOutput.atomsHaveTwoTopPorts wfOutput.atomsHaveTwoBottomPorts]
    exact Nat.mul_le_mul_left 4 atoms
  calc
    _ ≤ data.incidence.atomCount * (30 * data.incidence.atomCount ^ 3 * (4 * data.incidence.atomCount) ^ 3) + 1 := by
      gcongr
    _ = _ := by ring

/-- The actual original-domain sparse/far classifier has a source-atom
polynomial-to-k cost, times only the original OWN support-profile count. -/
theorem q1217_actual_sparse_far_source_cost (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    (q1217ActualSparseFarSplitting M lowest A candidate D T k).numCases ≤
      (1920 * M.data.incidence.atomCount ^ 7 + 1) ^ k * 2 ^ (initialLinkLabelSet M).card := by
  exact (q1217_actual_sparse_far_splitting_cost M lowest A candidate D T k).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (q1217_actual_sparse_output_base_cost M.data M.wellFormed A true T) k))

end Boltzmann.HardSphere
