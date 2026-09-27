import Boltzmann.Molecule.Definition317RelativeFinalInitialGate

/-!
# Actual same-pair event alias forced by a residual initial-atom gate

The unexcluded initial-past alternative forces a DIFFERENT retained original
atom on the SAME original unordered line pair. Its candidate event is the
actual original initial atom's event, with the SAME clock. The witness is
constructed by the inverse of the genuine complete actual-event bijection.
Repeated pairs are recorded explicitly, never collapsed to atom equality.
This is a necessary condition, not existence of a bad physical trajectory.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeFinalInitialAlias
open Classical Boltzmann.HardSphere
open Definition317RelativeFinalInitialGate Definition317RelativeActualPrefixEvents
open Definition317RelativeActualPrefixPairs
open scoped NNReal
noncomputable section

/-- Every residual gate identifies a concrete different retained original
atom on the same original pair, whose candidate clock is the initial atom's
actual clock. The original final-layer alternatives and every original
identity remain visible; no nonzero physical weight or failure is asserted. -/
theorem enabled_actual_or_final_initial_alias
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (named : whole.lineParticleEquiv = labels)
    {atom : ambient.incidence.Atom}
    (ready : IsEnabledNextCollisionAtom ambient completed atom) :
    IsEnabledNextCollisionAtom ambient (whole.completedBefore query) atom ∨
      (properDescendantsOf ambient atom = ∅ ∧ atom ∈ whole.completedBefore query ∧
        ((ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi ∨
          (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi + 1) ∧
        ∃ other : RetainedSubmoleculeAtom ambient completed,
          other.1 ≠ atom ∧
          ambient.incidence.lineEndpoints whole.moleculeWellFormed.atomsHaveTwoBottomPorts other.1 =
            ambient.incidence.lineEndpoints whole.moleculeWellFormed.atomsHaveTwoBottomPorts atom ∧
          candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv other) =
            whole.events.eventTime atom) := by
  rcases enabled_actual_or_final_initial_past admissible relative whole onlyC bounded domain named ready with actual | initial
  · exact Or.inl actual
  · apply Or.inr
    refine ⟨initial.1, initial.2.1, initial.2.2, ?_⟩
    let events := atomEquivActualCompleted admissible relative whole onlyC bounded
    let original : RetainedSubmoleculeAtom ambient (whole.completedBefore query) := ⟨atom, initial.2.1⟩
    let other := events.symm original
    have back : (events other).1 = atom := congrArg Subtype.val (events.apply_symm_apply original)
    have different : other.1 ≠ atom := fun equal => ready.2.1 (equal ▸ other.2)
    have pair := atomEquivActualCompleted_physicalEndpoints admissible relative whole onlyC bounded other
    change Sym2.map whole.lineParticleEquiv
      (ambient.incidence.lineEndpoints whole.moleculeWellFormed.atomsHaveTwoBottomPorts (events other).1) =
        Sym2.map labels
          (ambient.incidence.lineEndpoints whole.moleculeWellFormed.atomsHaveTwoBottomPorts other.1) at pair
    rw [named, back] at pair
    have timeRead := atomEquivActualCompleted_time admissible relative whole onlyC bounded other
    change whole.events.eventTime (events other).1 =
      candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv other) at timeRead
    rw [back] at timeRead
    exact ⟨other, different, ((Sym2.map.injective labels.injective) pair).symm, timeRead.symm⟩

end
end Boltzmann.Molecule.Definition317RelativeFinalInitialAlias
