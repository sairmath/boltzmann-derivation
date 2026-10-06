module

public import Boltzmann.HardSphere.ExtendedSeparationInterval
public import Boltzmann.HardSphere.RegularTrajectory

/-!
# Separation across finitely many collisions

A finite set of collision times partitions a closed time interval into
collision-free pieces. The endpoints remain included in every propagation
step, as required by the non-strict separation statement in Remark 4.2.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- Concatenate propagation on intervals whose interiors avoid a finite set.
This is an order-theoretic lemma: the predicate is arbitrary and the finite
set merely marks the endpoints at which consecutive pieces are joined. -/
theorem propagate_on_interval_of_finite_breaks
    (breaks : Set ℝ≥0) (hfinite : breaks.Finite)
    (P : ℝ≥0 → Prop) {T : ℝ≥0}
    (hstep : ∀ a b : ℝ≥0, a < b → b ≤ T →
      (∀ u ∈ Set.Ioo a b, u ∉ breaks) → P a → P b)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (hs : P s) : P t := by
  classical
  have aux : ∀ C : Finset ℝ≥0, ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
      (∀ u ∈ breaks, u ∈ Set.Ioo a b → u ∈ C) → P a → P b := by
    intro C
    induction C using Finset.induction_on with
    | empty =>
        intro a b hab hb hcover ha
        rcases hab.eq_or_lt with hab | hab
        · simpa only [← hab] using ha
        · apply hstep a b hab hb _ ha
          intro u hu hubreak
          exact Finset.notMem_empty u (hcover u hubreak hu)
    | @insert c C _ ih =>
        intro a b hab hb hcover ha
        by_cases hc : c ∈ Set.Ioo a b
        · have hpc : P c := by
            apply ih a c hc.1.le (hc.2.le.trans hb) _ ha
            intro u hubreak hu
            have hmem := hcover u hubreak ⟨hu.1, hu.2.trans hc.2⟩
            rcases Finset.mem_insert.mp hmem with hueq | huC
            · exact False.elim ((ne_of_lt hu.2) hueq)
            · exact huC
          apply ih c b hc.2.le hb _ hpc
          intro u hubreak hu
          have hmem := hcover u hubreak ⟨hc.1.trans hu.1, hu.2⟩
          rcases Finset.mem_insert.mp hmem with hueq | huC
          · exact False.elim ((ne_of_gt hu.1) hueq)
          · exact huC
        · apply ih a b hab hb _ ha
          intro u hubreak hu
          rcases Finset.mem_insert.mp (hcover u hubreak hu) with hueq | huC
          · exact False.elim (hc (hueq ▸ hu))
          · exact huC
  apply aux hfinite.toFinset s t hst ht _ hs
  intro u hu _
  exact hfinite.mem_toFinset.mpr hu

/-- Remark 4.2 on a finite horizon of an actual E-trajectory. Finitely many
collisions permit concatenation, and the absence of triple contact ensures
that the collision-free separation theorem applies at every joining time.
Both the initial and terminal distances use the original non-strict bound. -/
theorem ExtendedDynamicsCertificate.separated_on_finite_horizon
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    {T s t : ℝ≥0} {i j : Fin N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (hfinite : (collisionTimesUpTo epsilon certificate.trajectory T).Finite)
    (hmatching : ∀ a : ℝ≥0, a ≤ T →
      ActiveContactsFormMatching epsilon (certificate.trajectory a))
    (hij : i ≠ j) (hst : s ≤ t) (ht : t ≤ T)
    (hsep : epsilon ≤ dist
      (Boltzmann.position (certificate.trajectory s i))
      (Boltzmann.position (certificate.trajectory s j))) :
    epsilon ≤ dist
      (Boltzmann.position (certificate.trajectory t i))
      (Boltzmann.position (certificate.trajectory t j)) := by
  apply propagate_on_interval_of_finite_breaks
    (collisionTimesUpTo epsilon certificate.trajectory T) hfinite
    (fun u => epsilon ≤ dist
      (Boltzmann.position (certificate.trajectory u i))
      (Boltzmann.position (certificate.trajectory u j))) _ hst ht hsep
  intro a b hab hb hfree ha
  have interval : CollisionFreeInterval epsilon certificate.trajectory a b := by
    refine ⟨hab, Set.disjoint_left.mpr ?_⟩
    intro u hu hcollision
    exact hfree u hu ⟨hcollision, hu.2.le.trans hb⟩
  exact certificate.separated_on_collisionFreeInterval interval
    (hmatching a (hab.le.trans hb)) hij ha ⟨hab.le, le_rfl⟩

end

end Boltzmann.HardSphere
