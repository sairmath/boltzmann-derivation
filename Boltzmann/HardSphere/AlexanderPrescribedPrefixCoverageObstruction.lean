module

public import Boltzmann.HardSphere.AlexanderPrefixZeroLayerObstruction
public import Boltzmann.HardSphere.AlexanderPrescribedReductionCollisionCount

/-!
# Zero-time selection and independent empty-carrier obstructions

The oracle's empty-view conclusion is restricted to its separate zero-time
branch. No positive first-band history is forced empty. The independent
facts that an empty retained carrier cannot cover a genuine collision are
unchanged; the former before-tau corollaries are retired.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- The separate zero-time branch selects an empty completed atom subset. -/
theorem UniqueCMoleculePrefixReductionOracle.alexander_view_eq_empty_at_zero
    {d : ℕ} {data : MoleculeData} {ε : ℝ} {τ : ℝ≥0}
    (oracle : UniqueCMoleculePrefixReductionOracle d data ε τ)
    (history : AdmissibleHistory d data.incidence.lineCount ε 0) :
    oracle.view 0 history = .submolecule ∅ :=
  oracle.view_eq_empty_of_zeroLayer 0 history
    ((oracle.selectedLayerIndex_mem_band 0 history).index_eq_zero_iff.mpr rfl)

/-- A selected completed atom-submolecule at zero time is empty. -/
theorem UniqueCMoleculePrefixReductionOracle.alexander_completed_eq_empty_at_zero
    {d : ℕ} {data : MoleculeData} {ε : ℝ} {τ : ℝ≥0}
    (oracle : UniqueCMoleculePrefixReductionOracle d data ε τ)
    (history : AdmissibleHistory d data.incidence.lineCount ε 0)
    {completed : AtomSubmolecule data}
    (selected : oracle.view 0 history = .submolecule completed) : completed = ∅ := by
  exact CMoleculePrefixReductionView.submolecule.inj
    (selected.symm.trans (oracle.alexander_view_eq_empty_at_zero history))

/-- One actual strict incoming collision already precludes an embedding
into an empty retained atom carrier. No cardinality comparison is needed. -/
theorem alexander_no_incomingCollisionEmbedding_of_completed_empty
    {d N : ℕ} {data : MoleculeData} {ε : ℝ} {γ : RawTrajectory d N}
    {T r : ℝ≥0} {completed : AtomSubmolecule data} (empty : completed = ∅)
    (earlier : r < T) (collision : CollisionAt ε γ r) :
    ¬ Nonempty (AlexanderIncomingCollisionTime ε γ T ↪ RetainedSubmoleculeAtom data completed) := by
  subst completed
  rintro ⟨embedding⟩
  exact Finset.notMem_empty _ (embedding ⟨r, collision, earlier⟩).2

/-- A genuine reduction covering an actual collision cannot have an atom
realization by an empty retained ambient subset, regardless of the endpoint
convention at its possibly different horizon R. -/
theorem alexander_no_realized_prescribedReduction_of_completed_empty
    {d N : ℕ} {ambient target : MoleculeData} {ε : ℝ} {γ : RawTrajectory d N}
    {τ R r : ℝ≥0} {completed : AtomSubmolecule ambient} (empty : completed = ∅)
    (covered : r ≤ R) (collision : CollisionAt ε γ r) :
    ¬ Nonempty (PrescribedTopologicalReduction target ε γ τ R ×
      AtomSubmoleculeRealization ambient target completed) := by
  subst completed
  rintro ⟨⟨reduction, realization⟩⟩
  exact Finset.notMem_empty _ (reduction.closedCollisionRetainedAtomEmbedding realization
    ⟨r, ⟨zero_le, covered⟩, collision⟩).2


end Boltzmann.Molecule
