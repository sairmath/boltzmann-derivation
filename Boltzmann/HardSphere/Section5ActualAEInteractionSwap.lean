module

public import Boltzmann.HardSphere.Section5ActualAERawGateRelabel
public import Boltzmann.HardSphere.Section5TopologicalInteractions
public import Boltzmann.HardSphere.InteractionIndicatorsSwapMolecule

/-!
# Slot symmetry of the actual Definition 5.3 interaction

Canonical possible-overlap relabeling can reverse the two component slots.
The existing swap carriers and physical pair map are reused on the actual
disjoint composition. Swapping witnesses retains the exact original pieces;
the proved actual raw Boolean invariance transfers its truncation branch.
The body and stronger events share the contact and raw-gate comparison.
These identities hold pointwise, including exceptional selected inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem ambientComposed_swap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (molecules : Definition53DisjointMoleculePair N ell)
    (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition53SwapDisjointMoleculePair molecules).composedSubsets time initial =
      ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time initial := by
  funext label
  by_cases first : label ∈ molecules.first.particleSet
  · rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma
      molecules.composedSubsets time initial 0 label (by simpa),
      ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma
      (definition53SwapDisjointMoleculePair molecules).composedSubsets time initial 1 label (by simpa)]
    rfl
  · by_cases second : label ∈ molecules.second.particleSet
    · rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma
        molecules.composedSubsets time initial 1 label (by simpa),
        ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma
        (definition53SwapDisjointMoleculePair molecules).composedSubsets time initial 0 label (by simpa)]
      rfl
    · have originalInactive : ¬ ∃ index : Fin 2, label ∈ molecules.composedSubsets.subset index := by
        rintro ⟨index, member⟩
        fin_cases index <;> simp_all
      have swappedInactive : ¬ ∃ index : Fin 2,
          label ∈ (definition53SwapDisjointMoleculePair molecules).composedSubsets.subset index := by
        rintro ⟨index, member⟩
        fin_cases index <;> simp_all
      simp only [ambientComposedPartialFlowMap, dite_eq_right originalInactive, dite_eq_right swappedInactive]

/-- Swapping the two actual component slots preserves the physical
composed path through the existing identity-on-labels union chart. -/
theorem composedUnionTrajectory_swap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      (composedUnionTrajectory hd positive Lambda Gamma
        (definition53SwapDisjointMoleculePair molecules) initial)
      (definition53SwapUnionIndexEquiv molecules) := by
  intro time index
  have indexEq : (Fintype.equivFin (Definition51SubsetLabel
      (definition53SwapDisjointMoleculePair molecules).unionParticleSet)).symm
      (definition53SwapUnionIndexEquiv molecules index) =
        definition53SwapUnionCastEquiv molecules
          ((Fintype.equivFin (Definition51SubsetLabel molecules.unionParticleSet)).symm index) := by
    simp only [definition53SwapUnionIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  change ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time initial
      ((Fintype.equivFin (Definition51SubsetLabel molecules.unionParticleSet)).symm index).1 =
    ambientComposedPartialFlowMap hd positive Lambda Gamma
      (definition53SwapDisjointMoleculePair molecules).composedSubsets time initial
      ((Fintype.equivFin (Definition51SubsetLabel
        (definition53SwapDisjointMoleculePair molecules).unionParticleSet)).symm
          (definition53SwapUnionIndexEquiv molecules index)).1
  rw [indexEq, definition53SwapUnionCastEquiv_coe, ambientComposed_swap]

namespace Topological

private def swapContext
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial) :
    EdgeContext hd positive Lambda Gamma tau (definition53SwapDisjointMoleculePair molecules) initial :=
  ⟨context.secondReduction, context.firstReduction⟩

private theorem edgeNoninteraction_swap
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    EdgeNoninteraction context firstEdge secondEdge ↔
      EdgeNoninteraction (swapContext context) secondEdge firstEdge := by
  have paths := composedUnionTrajectory_swap hd positive Lambda Gamma molecules initial
  have contacts (time : ℝ≥0) : EdgePrecollisionAt context firstEdge secondEdge time ↔
      EdgePrecollisionAt (swapContext context) secondEdge firstEdge time := by
    have physical := paths.particlePairPrecollisionalAt_iff epsilon time
      (molecules.edgeParticlePair firstEdge secondEdge)
    rw [definition53SwapUnionIndexEquiv_edgeParticlePair] at physical
    constructor
    · rintro ⟨window, first, second, collision⟩
      exact ⟨window, second, first, physical.mp collision⟩
    · rintro ⟨window, second, first, collision⟩
      exact ⟨window, first, second, physical.mpr collision⟩
  unfold EdgeNoninteraction NoOverlap TruncatedOverlap
  apply or_congr
  · exact forall_congr' (fun time => not_congr (contacts time))
  · apply exists_congr
    intro time
    apply and_congr (contacts time)
    have gate := rawCausalGoverningValue_conjugate (epsilon := epsilon) paths
      Lambda Gamma time (molecules.edgeParticlePair firstEdge secondEdge)
    rw [definition53SwapUnionIndexEquiv_edgeParticlePair] at gate
    rw [gate]

/-- The genuine existential edge interaction is unchanged by reversing
both component slots and represented edges, for EVERY actual input. -/
theorem exists_edgeInteraction_swap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) (tau : ℝ≥0)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
      EdgeInteraction context firstEdge secondEdge) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau
      (definition53SwapDisjointMoleculePair molecules) initial,
      EdgeInteraction context secondEdge firstEdge) := by
  constructor
  · rintro ⟨context, interaction⟩
    exact ⟨swapContext context, (not_congr (edgeNoninteraction_swap context firstEdge secondEdge)).mp interaction⟩
  · rintro ⟨context, interaction⟩
    exact ⟨swapContext context, (not_congr (edgeNoninteraction_swap context secondEdge firstEdge)).mp interaction⟩


end Topological

private def swapContext
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial) :
    EdgeContext hd positive Lambda Gamma tau (definition53SwapDisjointMoleculePair molecules) initial :=
  ⟨context.secondReduction, context.firstReduction⟩

private theorem edgeNoninteraction_swap
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    EdgeNoninteraction context firstEdge secondEdge ↔
      EdgeNoninteraction (swapContext context) secondEdge firstEdge := by
  exact Topological.edgeNoninteraction_swap
    ⟨context.firstReduction.toTopological, context.secondReduction.toTopological⟩ firstEdge secondEdge

/-- The genuine existential edge interaction is unchanged by reversing
both component slots and represented edges, for EVERY actual input. -/
theorem exists_edgeInteraction_swap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) (tau : ℝ≥0)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
      EdgeInteraction context firstEdge secondEdge) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau
      (definition53SwapDisjointMoleculePair molecules) initial,
      EdgeInteraction context secondEdge firstEdge) := by
  constructor
  · rintro ⟨context, interaction⟩
    exact ⟨swapContext context, (not_congr (edgeNoninteraction_swap context firstEdge secondEdge)).mp interaction⟩
  · rintro ⟨context, interaction⟩
    exact ⟨swapContext context, (not_congr (edgeNoninteraction_swap context secondEdge firstEdge)).mp interaction⟩

end
end Boltzmann.HardSphere.Section5ActualAE
