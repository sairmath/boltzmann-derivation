module

public import Boltzmann.HardSphere.Section5ActualAEComposedAdmissibility
public import Boltzmann.HardSphere.Section5TopologicalPenroseSource

/-!
# Native governing semantics of all actual interaction factors

One original full-input conull set supplies globally admissible actual
compositions for every disjoint pair. Consequently BOTH signs of every
Definition-5.3 edge event use the original Chapter-4 governing property on
the same genuine composed history. This covers negative AL(F) factors too;
it does not infer domain membership from positivity or impose a context
certificate as input. Exceptional raw representatives retain their explicit
fallback and are not asserted to be pointwise paper dynamics there.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- ONE full-input AE set precedes every layer, disjoint molecule pair,
window, actual witnesses and edges. The original noninteraction disjunction
is evaluated with the native rule on the actual composed admissible history. -/
theorem ae_edgeNoninteraction_native
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (molecules : Definition53DisjointMoleculePair N ell),
        ∃ admissible : AdmissibleTrajectory epsilon
            (composedUnionTrajectory hd positive Lambda Gamma molecules initial),
          (∀ (query : ℝ≥0) (pair : DistinctParticlePair
              (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet))),
            rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
                (composedUnionTrajectory hd positive Lambda Gamma molecules initial) query pair =
              section4CausalHistoryGoverning .particleLineCount Lambda Gamma query
                (admissibleHistoryOfTrajectory _ admissible query) pair) ∧
          ∀ (tau : ℝ≥0) (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
            (firstEdge : molecules.first.data.incidence.Edge)
            (secondEdge : molecules.second.data.incidence.Edge),
            EdgeNoninteraction context firstEdge secondEdge ↔
              NoOverlap context firstEdge secondEdge ∨
                ∃ time, EdgePrecollisionAt context firstEdge secondEdge time ∧
                  section4CausalHistoryGoverning .particleLineCount Lambda Gamma time
                    (admissibleHistoryOfTrajectory _ admissible time)
                    (molecules.edgeParticlePair firstEdge secondEdge) = false := by
  filter_upwards [ae_composedUnionTrajectory_admissible_allMolecules hd positive Lambda Gamma]
    with initial good
  intro ell molecules
  let admissible := good ell molecules
  have gate (query : ℝ≥0) (pair : DistinctParticlePair
      (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet))) :
      rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
          (composedUnionTrajectory hd positive Lambda Gamma molecules initial) query pair =
        section4CausalHistoryGoverning .particleLineCount Lambda Gamma query
          (admissibleHistoryOfTrajectory _ admissible query) pair :=
    rawCausalGoverningValue_eq_governing Lambda Gamma _ query pair _ rfl
  refine ⟨admissible, gate, ?_⟩
  intro tau context firstEdge secondEdge
  unfold EdgeNoninteraction TruncatedOverlap
  simp only [gate]

/-- The ORIGINAL AL(F) possible-overlap factor is AE the original native
Definition-5.3 noninteraction indicator on its exact constructed component
edges. Every negative factor has a genuine composed history, regardless of
interaction support; off component support the separately proved neutral
value is retained. -/
theorem ae_possibleOverlapNoninteractionFactor_native
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ overlap : Definition510PossibleOverlap base,
        ∃ admissible : AdmissibleTrajectory epsilon
            (composedUnionTrajectory hd positive Lambda Gamma (possibleOverlapMolecules base overlap) initial),
          ∀ (tau : ℝ≥0)
            (context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial),
            possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial =
              if (NoOverlap context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) ∨
                ∃ time, EdgePrecollisionAt context (componentEdge base overlap.firstEdge)
                    (componentEdge base overlap.secondEdge) time ∧
                  section4CausalHistoryGoverning .particleLineCount Lambda Gamma time
                    (admissibleHistoryOfTrajectory _ admissible time)
                    ((possibleOverlapMolecules base overlap).edgeParticlePair
                      (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)) = false)
                then 1 else 0 := by
  filter_upwards [ae_edgeNoninteraction_native (N := N) hd positive Lambda Gamma] with initial native
  intro overlap
  obtain ⟨admissible, _gate, event⟩ := native ell (possibleOverlapMolecules base overlap)
  refine ⟨admissible, ?_⟩
  intro tau context
  rw [possibleOverlapNoninteractionFactor_eq_definition53 base hd positive Lambda Gamma tau overlap initial context,
    propext (event tau context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge))]
  split_ifs <;> rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
