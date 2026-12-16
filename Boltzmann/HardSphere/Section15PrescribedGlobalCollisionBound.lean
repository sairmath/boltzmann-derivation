module

public import Boltzmann.HardSphere.Section15PrescribedActualWord
public import Boltzmann.HardSphere.AlexanderFiniteCanonicalSelection
public import Mathlib.Data.Set.Finite.Lattice

/-!
# A prescribed finite selector has only finitely many collisions in all time

The actual word theorem bounds every strict horizon by the original atom
count. Every finite subset of the whole collision set lies below one
larger query, so the same bound applies to it. An infinite collision set
would have a finite subset of one larger cardinality, a contradiction.
The original finite selector supplies horizon regularity internally.

No global collision-count assumption, successful replay assumption,
assembled geometry or associated reduction is supplied. The bound uses
the original ambient molecule and keeps actual zero-time collisions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

/-- Local finite histories of the actual prescribed certificate and its
proved replay bound imply a finite global event set with the original cap. -/
theorem ModifiedDynamicsCertificate.section15_prescribed_global_collision_bound
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d data.incidence.lineCount}
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15PrescribedHistoryGoverning labels) initial)
    (regular : ∀ query : ℝ≥0, RegularTrajectoryOn epsilon certificate.trajectory query) :
    (collisionTimes epsilon certificate.trajectory).Finite ∧
      (collisionTimes epsilon certificate.trajectory).ncard ≤ Fintype.card data.incidence.Atom := by
  have subsetBound (events : Set ℝ≥0) (finite : events.Finite)
      (subset : events ⊆ collisionTimes epsilon certificate.trajectory) :
      events.ncard ≤ Fintype.card data.incidence.Atom := by
    obtain ⟨upper, bounded⟩ := finite.bddAbove
    have strict : events ⊆ collisionTimesUpTo epsilon certificate.trajectory (upper + 1) ∩
        Iio (upper + 1) := by
      intro time member
      have before : time < upper + 1 :=
        lt_of_le_of_lt (bounded member) (lt_add_of_pos_right upper zero_lt_one)
      exact ⟨⟨subset member, before.le⟩, before⟩
    have finiteStrict : (collisionTimesUpTo epsilon certificate.trajectory (upper + 1) ∩
        Iio (upper + 1)).Finite :=
      (regular (upper + 1)).collisionTimesFinite.subset inter_subset_left
    have cap := certificate.section15_prescribed_actual_collisionCount_le labels (regular (upper + 1)) wf
    rw [(regular (upper + 1)).strictPastCollisionCount_eq_ncard] at cap
    exact (Set.ncard_le_ncard strict finiteStrict).trans cap
  have finite : (collisionTimes epsilon certificate.trajectory).Finite := by
    by_contra infinite
    obtain ⟨events, subset, finite, card⟩ :=
      Set.Infinite.exists_subset_ncard_eq infinite (Fintype.card data.incidence.Atom + 1)
    have impossible := subsetBound events finite subset
    rw [card] at impossible
    omega
  exact ⟨finite, subsetBound _ finite Subset.rfl⟩

/-- The original constructed selector supplies local regularity itself;
every selected good-state trajectory has the proved GLOBAL collision cap. -/
theorem section15ConstructedPrescribedSelection_global_collision_bound
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (initial : Configuration d data.incidence.lineCount)
    (outside : initial ∉ (alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)).exceptional) :
    let certificate := (alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)).certificate initial outside
    (collisionTimes epsilon certificate.trajectory).Finite ∧
      (collisionTimes epsilon certificate.trajectory).ncard ≤ Fintype.card data.incidence.Atom := by
  apply ModifiedDynamicsCertificate.section15_prescribed_global_collision_bound wf labels
  intro query
  exact ⟨((alexanderFiniteCanonicalSelection dimension positive
    (section15PrescribedHistoryGoverning labels)).certificate initial outside).admissible,
    alexanderFiniteCanonicalSelection_finite dimension positive
    (section15PrescribedHistoryGoverning labels) initial outside query⟩

end
end Boltzmann.HardSphere
