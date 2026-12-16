module

public import Boltzmann.HardSphere.AlexanderMatchingForwardTransition
public import Boltzmann.HardSphere.AlexanderMatchingBackwardTransition
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Smooth compatibility of the actual matching atlas

Every actual atlas overlap is covered by one of the two radius orders.
For a smaller target radius the transition is a genuine forward matching
observation. For a larger target radius it is the actual fixed-mask
backward reconstruction, with mask stability supplied by the already
proved topological charts. Both are proved smooth on the precise overlap,
not on the off-source extensions of the partial maps.

This gives a manifold compatibility value for the existing explicitly
constructed matching ChartedSpace on the unchanged ordinary quotient
topology. The model is the actual finite Euclidean configuration space.
No alternate atlas or assumed transition regularity is used. Separation,
countability and the regularity of the invariant physical flow are
distinct conclusions proved in their own modules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Any ordered pair of genuine matching charts has smooth coordinate
transition on its exact open overlap. The proof derives both anchors
from the actual chart domains before splitting the two radius orders. -/
theorem contDiffOn_alexanderMatchingAtlas_transition
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (e e' : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (Boltzmann.Configuration d N))
    (first : e ∈ alexanderMatchingAtlas hε) (second : e' ∈ alexanderMatchingAtlas hε) :
    ContDiffOn ℝ ⊤ (fun X : Boltzmann.Configuration d N => e' (e.symm X))
      (e.target ∩ e.symm ⁻¹' e'.source) := by
  obtain ⟨m, M, δ, hδ, sourceWitness, rfl⟩ := first
  obtain ⟨n, L, η, hη, targetWitness, rfl⟩ := second
  intro X member
  have sourceMember : X ∈ matchingChronologyDomain ε (2 * δ) M := by
    simpa only [matchingTopologicalChart_target] using member.1
  let W : matchingChronologyDomain ε (2 * δ) M := ⟨X, sourceMember⟩
  obtain ⟨V, represents⟩ : ∃ V : matchingChronologyDomain ε (2 * η) L,
      matchingCenteredQuotientEvaluation hε hη L V =
        (matchingTopologicalChart hε hδ M sourceWitness).symm X := by
    have inRange : (matchingTopologicalChart hε hδ M sourceWitness).symm X ∈
        range (matchingCenteredQuotientEvaluation hε hη L) := by
      simpa only [mem_preimage, matchingTopologicalChart_source] using member.2
    exact inRange
  have sourceValue : (matchingTopologicalChart hε hδ M sourceWitness).symm X =
      matchingCenteredQuotientEvaluation hε hδ M W :=
    matchingTopologicalChart_symm_apply hε hδ M sourceWitness W
  have same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V := sourceValue.symm.trans represents.symm
  rcases le_or_gt η δ with smaller | larger
  · exact (contDiffAt_matchingTopologicalChart_transition_of_radius_le hε hδ hη
      M L sourceWitness targetWitness W V same smaller).contDiffWithinAt
  · exact (contDiffAt_matchingTopologicalChart_transition_of_radius_lt hε hδ hη
      M L sourceWitness targetWitness W V same larger).contDiffWithinAt

/-- The actual matching ChartedSpace has the proved differentiable
compatibility on the unchanged ordinary quotient. This opt-in value
uses the regularity of the actual raw branch kernels; no caller-supplied
atlas, chart compatibility, inverse or manifold hypothesis is accepted. -/
theorem isManifold_alexanderMatchingChartedSpace
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
    IsManifold (modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) ⊤
      (AlexanderCollisionQuotient d N ε hε) := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℝ (Boltzmann.Configuration d N))
    ⊤ (AlexanderCollisionQuotient d N ε hε)
  intro e e' first second
  have firstActual : e ∈ alexanderMatchingAtlas hε := first
  have secondActual : e' ∈ alexanderMatchingAtlas hε := second
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ,
    OpenPartialHomeomorph.coe_trans, Function.comp_def, id_eq, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source] using
      contDiffOn_alexanderMatchingAtlas_transition hε e e' firstActual secondActual

end Boltzmann.HardSphere
