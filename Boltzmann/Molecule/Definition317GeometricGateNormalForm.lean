module

public import Boltzmann.Molecule.Definition317RelativeEnabledPast
public import Boltzmann.Molecule.Definition317ActualRelativePrefixAE

/-!
# Exact original geometric gate as actual gate plus initial-past residual

On one physical-initial conull set, the literal Definition 3.17 gate on an
actual C-history is exactly the actual strict-past next-atom gate OR its
remaining initial-past geometric witness. The actual-prefix geometry in
the reverse direction is constructed by the existing physical theorem.
The residual keeps the ORIGINAL relative geometry and original pair; no
event identity, missing source restriction or residual exclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317GeometricGateNormalForm
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativeEnabledPast
open scoped NNReal
noncomputable section

/-- The remaining ORIGINAL Definition 3.17 witness: a genuine geometric
prefix omits and enables an already-past original atom without proper
descendants, at the queried original physical pair. This is a fully defined
subcase of the original existential test, not an oracle about its truth. -/
def InitialPastResidual
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (labels : NormalizedLineLabeling data.incidence)
    {gamma : RawTrajectory d data.incidence.lineCount}
    (whole : AssociatedTopologicalReduction data epsilon gamma tau)
    (query : ℝ≥0) (pair : DistinctParticlePair data.incidence.lineCount) : Prop :=
  ∃ completed : AtomSubmolecule data,
    Definition317GeometricPrefix (epsilon := epsilon) tau labels (restrictTrajectory gamma query) completed ∧
    ∃ atom : data.incidence.Atom,
      IsEnabledNextCollisionAtom data completed atom ∧
      NormalizedParticlePairIntersectsAtAtom data labels pair atom ∧
      properDescendantsOf data atom = ∅ ∧ atom ∈ whole.completedBefore query

/-- ONE physical-initial conull set gives the exact literal geometric gate
on EVERY actual named admissible C-history: actual strict-past gate OR the
explicit initial-past geometric residual. The reverse actual-gate branch
uses a constructed genuine relative prefix; it is not a supplied premise. -/
theorem ae_actualReduction_geometric_gate_iff
    {d : ℕ} {data : MoleculeData} (wf : data.WellFormed) (onlyC : data.IsCMolecule)
    (labels : NormalizedLineLabeling data.incidence)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (whole : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → whole.lineParticleEquiv = labels →
        AdmissibleTrajectory epsilon gamma →
        ∀ query : ℝ≥0, query ≤ associatedTransportTime data tau.1 →
          ∀ (history : AdmissibleHistory d data.incidence.lineCount epsilon query),
            history.1 = restrictTrajectory gamma query →
            ∀ pair : DistinctParticlePair data.incidence.lineCount,
              definition317GeometricGoverning tau.1 labels query history pair = true ↔
                MoleculePrescribedGate data labels (whole.completedBefore query) pair ∨
                  InitialPastResidual labels whole query pair := by
  filter_upwards [Definition317ActualRelativePrefix.ae_actualReduction_geometricPrefix
    wf.parentAcyclic.definition73AtomLinearization wf onlyC labels
    wf.definition73AtomBranchPresentationFamily hd positive tau] with initial geometry
  intro gamma whole initialized named admissible query bounded history sameHistory pair
  have actualGeometry := geometry gamma whole initialized named query bounded
  constructor
  · intro enabled
    obtain ⟨completed, shape, atom, ready, atPair⟩ :=
      (definition317GeometricGoverning_eq_true_iff tau.1 labels query history pair).mp enabled
    rw [sameHistory] at shape
    rcases shape with zero | ⟨candidate, ⟨relative⟩⟩
    · have actualEmpty : whole.completedBefore query = ∅ := by
        rw [zero.1]
        ext atom
        simp only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
          Finset.mem_univ, true_and, not_lt_zero, Finset.notMem_empty]
      apply Or.inl
      refine ⟨atom, ?_, atPair⟩
      simpa only [actualEmpty, zero.2] using ready
    · rcases enabled_actual_or_initial_past admissible relative whole onlyC bounded named ready with actual | initialPast
      · exact Or.inl ⟨atom, actual, atPair⟩
      · exact Or.inr ⟨completed, Or.inr ⟨candidate, ⟨relative⟩⟩,
          atom, ready, atPair, initialPast⟩
  · intro gate
    apply (definition317GeometricGoverning_eq_true_iff tau.1 labels query history pair).mpr
    rcases gate with actual | ⟨completed, shape, atom, ready, atPair, _initialPast⟩
    · refine ⟨whole.completedBefore query, ?_, actual⟩
      rw [sameHistory]
      exact actualGeometry
    · refine ⟨completed, ?_, atom, ready, atPair⟩
      rw [sameHistory]
      exact shape

end
end Boltzmann.Molecule.Definition317GeometricGateNormalForm
