import Boltzmann.HardSphere.AlexanderPrefixZeroLayerObstruction
import Boltzmann.HardSphere.AlexanderPrescribedReductionCollisionCount

/-!
# First-band event-coverage obstruction for the existing prescribed oracle

The CURRENT prescribed prefix oracle forces an empty atom-submolecule before
tau, because its completed-layer index is zero there. If an actual earlier
collision already lies in that history, its incoming event cannot map into
the selected retained atom carrier. Likewise no genuine prescribed reduction
covering that event can be realized by those empty retained atoms.

These are exact dependency implications with the existing oracle kept as an
explicit input. No oracle is constructed, no semantic soundness is assumed,
and no full physical countermodel or refutation of the paper is claimed. In
particular an obstruction to filling this interface is not a new premise
accepted for the prescribed-dynamics theorem.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- The CURRENT oracle chooses the empty completed atom subset strictly
before tau, by its explicit completed-layer and zero-layer fields. -/
theorem UniqueCMoleculePrefixReductionOracle.alexander_view_eq_empty_of_lt_tau
    {d : ℕ} {data : MoleculeData} {ε : ℝ} {τ T : ℝ≥0}
    (oracle : UniqueCMoleculePrefixReductionOracle d data ε τ)
    (history : AdmissibleHistory d data.incidence.lineCount ε T) (before : T < τ) :
    oracle.view T history = .submolecule ∅ :=
  oracle.view_eq_empty_of_zeroLayer T history
    (prescribedLayerIndex_eq_zero_of_lt_tau (oracle.layerIndex T history) before)

/-- If the selected view is presented as a completed atom-submolecule in
the first band, its literal atom subset is empty. -/
theorem UniqueCMoleculePrefixReductionOracle.alexander_completed_eq_empty_of_lt_tau
    {d : ℕ} {data : MoleculeData} {ε : ℝ} {τ T : ℝ≥0}
    (oracle : UniqueCMoleculePrefixReductionOracle d data ε τ)
    (history : AdmissibleHistory d data.incidence.lineCount ε T) (before : T < τ)
    {completed : AtomSubmolecule data}
    (selected : oracle.view T history = .submolecule completed) : completed = ∅ := by
  have same : CMoleculePrefixReductionView.submolecule completed = .submolecule ∅ :=
    selected.symm.trans (oracle.alexander_view_eq_empty_of_lt_tau history before)
  exact CMoleculePrefixReductionView.submolecule.inj same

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

/-- For an actual admissible first-band history containing an earlier
collision, the CURRENT selected view cannot receive its incoming events
as distinct retained ambient atoms. The oracle is an explicit input only. -/
theorem UniqueCMoleculePrefixReductionOracle.alexander_no_incomingCollisionEmbedding_before_tau
    {d : ℕ} {data : MoleculeData} {ε : ℝ} {τ T r : ℝ≥0}
    (oracle : UniqueCMoleculePrefixReductionOracle d data ε τ)
    {γ : RawTrajectory d data.incidence.lineCount}
    (admissible : AdmissibleTrajectory ε γ) (before : T < τ) (earlier : r < T)
    (collision : CollisionAt ε γ r) {completed : AtomSubmolecule data}
    (selected : oracle.view T (admissibleHistoryOfTrajectory γ admissible T) =
      .submolecule completed) :
    ¬ Nonempty (AlexanderIncomingCollisionTime ε γ T ↪ RetainedSubmoleculeAtom data completed) :=
  alexander_no_incomingCollisionEmbedding_of_completed_empty
    (oracle.alexander_completed_eq_empty_of_lt_tau _ before selected) earlier collision

/-- The CURRENT selected first-band atom subset cannot simultaneously be
realized by any genuine prescribed prefix reduction whose horizon covers
an actual collision. No new relation or soundness field is assumed. -/
theorem UniqueCMoleculePrefixReductionOracle.alexander_no_realized_prefix_covering_collision_before_tau
    {d : ℕ} {data target : MoleculeData} {ε : ℝ} {τ T R r : ℝ≥0}
    (oracle : UniqueCMoleculePrefixReductionOracle d data ε τ)
    {γ : RawTrajectory d data.incidence.lineCount}
    (admissible : AdmissibleTrajectory ε γ) (before : T < τ)
    (covered : r ≤ R) (collision : CollisionAt ε γ r)
    {completed : AtomSubmolecule data}
    (selected : oracle.view T (admissibleHistoryOfTrajectory γ admissible T) =
      .submolecule completed) :
    ¬ Nonempty (PrescribedTopologicalReduction target ε γ τ R ×
      AtomSubmoleculeRealization data target completed) :=
  alexander_no_realized_prescribedReduction_of_completed_empty
    (oracle.alexander_completed_eq_empty_of_lt_tau _ before selected) covered collision

end Boltzmann.Molecule
