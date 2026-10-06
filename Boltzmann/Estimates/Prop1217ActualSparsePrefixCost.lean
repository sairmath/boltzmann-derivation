module

public import Boltzmann.Estimates.Prop1217ActualSparseSourceCost
public import Boltzmann.Estimates.Prop1213ActualHalfWitnessBudget

/-!
# Sparse actual classifier cost in the original pre-deletion carriers

Each literal O surgery retains a subtype of the original atom carrier,
so its prefix cannot increase the atom count. The actual raw-link/line
transport preserves the original initial support cardinal exactly. The
concrete sparse/far classifier cost is therefore paid entirely by the
pre-deletion molecule's atoms and H0, with no substituted carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- The genuine retained-atom reader of every literal O surgery proves
that the entire actual prefix cannot increase the original atom count. -/
theorem q1217_actual_prefix_atom_count_le {source target : MoleculeData}
    (trace : ODeletionPrefix source target) : target.incidence.atomCount ≤ source.incidence.atomCount := by
  induction trace with
  | done _ _ => exact le_rfl
  | step first _rest ih =>
      have stepBound := Fintype.card_le_of_injective
        (fun atom => (first.atomEquiv.symm atom).val)
        (fun a b equal => first.atomEquiv.symm.injective (Subtype.ext equal))
      simp only [Identity.card] at stepBound
      exact ih.trans stepBound

/-- The same original H0 cardinal survives surgery, even for initial
lines which have become empty. Raw link identities are not replaced. -/
theorem q1217_actual_prefix_initial_label_count (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) : (initialLinkLabelSet N).card = (initialLinkLabelSet M).card := by
  unfold initialLinkLabelSet
  rw [Finset.card_image_of_injective _ N.labels.injective,
    Finset.card_image_of_injective _ M.labels.injective]
  have count := congrArg Finset.card (q1213_actual_prefix_initial_support M N trace)
  simpa only [Finset.card_map] using count.symm

/-- The actual current-output sparse/far classifier is bounded by a
polynomial in original pre-O atoms and the original pre-O support. -/
theorem q1217_actual_sparse_far_original_cost (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (lowest : N.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule N.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    (q1217ActualSparseFarSplitting N lowest A candidate D T k).numCases ≤
      (1920 * M.data.incidence.atomCount ^ 7 + 1) ^ k * 2 ^ (initialLinkLabelSet M).card := by
  have bound := q1217_actual_sparse_far_source_cost N lowest A candidate D T k
  rw [q1217_actual_prefix_initial_label_count M N trace] at bound
  apply bound.trans
  have atoms := q1217_actual_prefix_atom_count_le trace
  gcongr

end Boltzmann.HardSphere
