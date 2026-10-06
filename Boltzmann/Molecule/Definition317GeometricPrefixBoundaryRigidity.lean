module

public import Boltzmann.Molecule.Definition317RelativeActualPrefixEvents
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
public import Boltzmann.Molecule.Section5ActualReductionCollisionGate

/-!
# Empty-history and terminal rigidity of arbitrary geometric witnesses

The exact physical event bijection forces an arbitrary relative candidate
to be empty when there is no strict-past collision, and to exhaust the
ambient atoms when all actual events are strictly past. These extremal
cases give a reverse collision implication for an empty physical past and
geometric gate rejection at the original strict-domain terminal time.
No uniqueness of intermediate relative embeddings is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317GeometricPrefixBoundaryRigidity
open Classical Boltzmann.HardSphere Definition317RelativePrefixEvents
open Definition317RelativeActualPrefixEvents
open scoped NNReal
noncomputable section

/-- With no actual strict-past collision, EVERY geometric witness has the
literal empty ambient atom set, including at query zero. -/
theorem completed_eq_empty_of_no_strict_past
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (noPast : ∀ time < query, ¬ CollisionAt epsilon gamma time)
    {completed : AtomSubmolecule ambient}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (restrictTrajectory gamma query) completed) : completed = ∅ := by
  rcases geometry with zero | ⟨candidate, ⟨relative⟩⟩
  · exact zero.2
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro atom retained
    let event := atomEquivStrictPast admissible relative ⟨atom, retained⟩
    exact noPast event.1.time event.2 event.1.collisionAt

/-- Once all original C-atoms are strictly past, EVERY full relative
geometric witness exhausts the entire original atom carrier. The conclusion
uses finite cardinality only in this extremal full-carrier case. -/
theorem completed_eq_univ_of_all_before
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau)
    (allBefore : ∀ atom, whole.events.eventTime atom < query)
    {completed : AtomSubmolecule ambient}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (restrictTrajectory gamma query) completed) : completed = Finset.univ := by
  rcases geometry with zero | ⟨candidate, ⟨relative⟩⟩
  · rw [zero.2]
    apply Finset.ext
    intro atom
    exact False.elim (by simpa only [zero.1, not_lt_zero] using allBefore atom)
  · have actualFull : whole.completedBefore query = Finset.univ := by
      ext atom
      simp only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      exact allBefore atom
    have same := card_eq_actual_completedBefore admissible relative whole onlyC bounded
    rw [actualFull] at same
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) same.ge

/-- The genuine geometric rule has the reverse collision implication on
an actual C-history with no strict-past collisions. The no-past condition
is a physical history property, not an assumed completed-subset identity. -/
theorem collision_of_geometricGoverning_of_no_strict_past
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
    (onlyC : ambient.IsCMolecule) (named : whole.lineParticleEquiv = labels)
    (bounded : query ≤ associatedTransportTime ambient tau)
    (noPast : ∀ time < query, ¬ CollisionAt epsilon gamma time)
    (history : AdmissibleHistory d ambient.incidence.lineCount epsilon query)
    (sameHistory : history.1 = restrictTrajectory gamma query)
    (pair : DistinctParticlePair ambient.incidence.lineCount)
    (precollisional : ParticlePairPrecollisionalAt epsilon gamma query pair)
    (enabled : definition317GeometricGoverning tau labels query history pair = true) :
    ParticlePairCollisionAt epsilon gamma query pair := by
  obtain ⟨completed, geometry, gate⟩ :=
    (definition317GeometricGoverning_eq_true_iff tau labels query history pair).mp enabled
  rw [sameHistory] at geometry
  have empty := completed_eq_empty_of_no_strict_past admissible noPast geometry
  have actualEmpty : whole.completedBefore query = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro atom retained
    have before : whole.events.eventTime atom < query := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using retained
    let event := whole.events.collisionEquiv ⟨atom, onlyC atom⟩
    have eventTime : event.time = whole.events.eventTime atom :=
      (whole.events.collision_time ⟨atom, onlyC atom⟩).symm
    exact noPast event.time (eventTime ▸ before) event.collisionAt
  apply (whole.section5_particlePairCollision_iff_completedBeforeGate query bounded pair).mpr
  refine ⟨precollisional, ?_⟩
  simpa only [named, actualEmpty, empty] using gate

private theorem eventTime_lt_horizon
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (atom : ambient.incidence.Atom) :
    whole.events.eventTime atom < associatedTransportTime ambient tau.1 := by
  have upper := (domain.1 atom).2
  change (whole.events.eventTime atom : ℝ) +
      ((ambient.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) <
      ((ambient.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) at upper
  have layerBound : ((ambient.layers.atomLayer atom).1 : ℝ) ≤ ambient.layers.bounds.ellHi := by
    exact_mod_cast (ambient.layers.atomLayer atom).le_upper
  have width : (0 : ℝ) ≤ tau.1 := NNReal.coe_nonneg _
  have multiplied := mul_le_mul_of_nonneg_right layerBound width
  apply NNReal.coe_lt_coe.mp
  change (whole.events.eventTime atom : ℝ) <
    ((ambient.layers.bounds.ellHi - ambient.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ)
  rw [Nat.cast_add, Nat.cast_sub ambient.layers.bounds.nonempty, Nat.cast_one]
  nlinarith [upper, multiplied]

/-- Every geometric prefix at the actual closed terminal time contains
ALL original atoms. The original clock origin and complete strict-domain
hypothesis supply exhaustion; terminal time need not be a regular query. -/
theorem completed_eq_univ_at_terminal
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (terminal : query = associatedTransportTime ambient tau.1)
    {completed : AtomSubmolecule ambient}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau.1 labels
      (restrictTrajectory gamma query) completed) : completed = Finset.univ := by
  subst query
  exact completed_eq_univ_of_all_before admissible whole onlyC le_rfl
    (eventTime_lt_horizon whole domain) geometry

/-- At the CLOSED original terminal time, the strict physical domain has
already exhausted every actual atom. Thus every geometric candidate is
full and no atom remains enabled. This is gate rejection, independent of
any outgoing germ beyond the associated window. -/
theorem geometricGoverning_terminal_false
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (history : AdmissibleHistory d ambient.incidence.lineCount epsilon
      (associatedTransportTime ambient tau.1))
    (sameHistory : history.1 = restrictTrajectory gamma (associatedTransportTime ambient tau.1))
    (pair : DistinctParticlePair ambient.incidence.lineCount) :
    definition317GeometricGoverning tau.1 labels _ history pair = false := by
  apply (definition317GeometricGoverning_eq_false_iff tau.1 labels _ history pair).mpr
  intro completed geometry
  rw [sameHistory] at geometry
  have full := completed_eq_univ_at_terminal admissible whole onlyC domain rfl geometry
  rintro ⟨atom, ready, _pairOn⟩
  exact ready.2.1 (full ▸ Finset.mem_univ atom)

end
end Boltzmann.Molecule.Definition317GeometricPrefixBoundaryRigidity
