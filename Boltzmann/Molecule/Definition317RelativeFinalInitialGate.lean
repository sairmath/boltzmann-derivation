import Boltzmann.Molecule.Definition317RelativeEnabledPast

/-!
# Literal layer location of the remaining initial-atom gate alternative

The only enabled atoms not proved actually enabled are already-past atoms
without proper descendants. Actual early-layer coverage forces their
original local layer to be at least the candidate's final layer. The
original event-time lower bound and the candidate's LITERAL closed terminal
band force it to be at most one higher. Both choices are retained, including
overlapping endpoint bands and the partial first-layer convention.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeFinalInitialGate
open Classical Boltzmann.HardSphere
open Definition317RelativeEnabledPast Definition317RelativePrefixEarlyCoverage
open scoped NNReal
noncomputable section

/-- The remaining already-past initial atom lies in exactly one of the
two possible final local layers, derived from original coverage and actual
clock bounds. No floor index, shortened final band or false exclusion of
the residual alternative is introduced. -/
theorem enabled_actual_or_final_initial_past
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
          (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi + 1)) := by
  rcases enabled_actual_or_initial_past admissible relative whole onlyC bounded named ready with actual | initial
  · exact Or.inl actual
  · apply Or.inr
    refine ⟨initial.1, initial.2, ?_⟩
    have lower := enabled_localLayer_lower_bound admissible relative whole onlyC bounded domain atom ready
    have timeBefore : whole.events.eventTime atom < query := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using initial.2
    have queryUpper : query ≤ ((candidate.data.layers.bounds.ellHi + 1 : ℕ) : ℝ≥0) * tau.1 := by
      rcases candidate.reduction.terminal_in_band with band | first
      · exact band.2
      · apply first.2.2.trans
        calc
          tau.1 = (1 : ℝ≥0) * tau.1 := (one_mul _).symm
          _ ≤ ((candidate.data.layers.bounds.ellHi + 1 : ℕ) : ℝ≥0) * tau.1 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ candidate.data.layers.bounds.ellHi + 1 by omega)) zero_le
    have upper : (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 ≤
        candidate.data.layers.bounds.ellHi + 1 := by
      by_contra denied
      have offsetBound : candidate.data.layers.bounds.ellHi + 1 ≤
          (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo := by omega
      have timeBound : ((candidate.data.layers.bounds.ellHi + 1 : ℕ) : ℝ≥0) * tau.1 ≤
          whole.events.eventTime atom :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast offsetBound) (zero_le : (0 : ℝ≥0) ≤ tau.1)).trans
          (whole.layer_time atom).1
      exact (not_lt_of_ge (queryUpper.trans timeBound)) timeBefore
    omega

end
end Boltzmann.Molecule.Definition317RelativeFinalInitialGate
