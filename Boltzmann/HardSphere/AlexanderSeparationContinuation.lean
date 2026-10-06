module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous continuation of the separation inequality

A continuous real-valued observable on nonnegative time cannot cross below
a threshold if every threshold contact has a right interval on which the
observable stays above the threshold. This is the purely topological step
in the separation argument; the actual collision dynamics must supply its
explicit boundary hypothesis. No differentiability or local finiteness of
contact times is used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Right-sided preservation at every threshold contact propagates the
threshold inequality from any nonnegative starting time to every later
time. The boundary condition is only required when `f a = ε`; strict
interior points are handled by continuity. -/
theorem separation_of_continuous_of_contact_right_interval
    (f : ℝ≥0 → ℝ) (ε : ℝ) (hf : Continuous f)
    (hcontact : ∀ a : ℝ≥0, f a = ε →
      ∃ b : ℝ≥0, a < b ∧ ∀ u ∈ Ioc a b, ε ≤ f u)
    (s t : ℝ≥0) (hst : s ≤ t) (hs : ε ≤ f s) : ε ≤ f t := by
  have hclosed : IsClosed {a : ℝ≥0 | ε ≤ f a} :=
    isClosed_le continuous_const hf
  have hprop : Icc s t ⊆ {a : ℝ≥0 | ε ≤ f a} := by
    apply (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hs
    intro a ha
    have haa : ε ≤ f a := ha.1
    rcases eq_or_lt_of_le haa with heq | hlt
    · obtain ⟨b, hab, hb⟩ := hcontact a heq.symm
      exact mem_of_superset (Ioc_mem_nhdsGT hab) hb
    · have hnhds : {u : ℝ≥0 | ε < f u} ∈ 𝓝 a :=
        (isOpen_lt continuous_const hf).mem_nhds hlt
      exact mem_of_superset (nhdsWithin_le_nhds hnhds)
        (fun u hu => show ε ≤ f u from le_of_lt hu)
  exact hprop ⟨hst, le_rfl⟩

end Boltzmann.HardSphere
