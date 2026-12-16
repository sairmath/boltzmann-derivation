module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateTotalCrossDeficit
public import Boltzmann.Molecule.Cutting.ToyPathCandidateSelection

/-!
# All original cross bonds at the actual successive layer choices

The same native candidate, parameter record, source caps, orientation, and
Definition 11.23 choices are retained. The already proved all-cross deficit
is rewritten through the actual previous/upper/lower selection equalities.
The lower nonemptiness witness may be the exact witness supplied by the
source-realization theorem; it changes no atom, edge, label, or scalar.

This is an incidence conclusion, not a claim of nonzero physical operator
contribution. It supplies no new upper atom on the counted root continuations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

private abbrev selectedCrossDeficitLayerOrder {bounds : LayerBounds} :
    LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

attribute [local instance] selectedCrossDeficitLayerOrder

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂

/-- At the literal successive maxima, all original cross bonds lose at
least two relative to the unchanged original v-star count. The statement
accepts every lower-choice proof, including the existing same-parameter
source witness, and makes no extra upper-incidence or support assumption. -/
theorem candidate_selected_totalCrossBonds_add_two_le
    (orientation : (M).data.incidence.BondOrientationWellFormed)
    {C C' : ℝ} (hC : 2 ≤ C) (hC' : 1 ≤ C')
    (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    let previous := ToyLayerSelection.choose Finset.univ (M).data.layers.toyCrossingCount C
      ((M).definition71Rho : ℝ)
      (candidate_upper_candidates_nonempty parameters hL m hcap₁ hcap₂ hC hlarge)
    let upper := ToyLayerSelection.upperSuccessor (M).data.layers C ((M).definition71Rho : ℝ)
      (candidate_upper_candidates_nonempty parameters hL m hcap₁ hcap₂ hC hlarge)
      (candidate_top_threshold parameters hL m hcap₁ hcap₂ hlarge)
    ∀ hLower : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
        ((M).data.layers.toyConnectionCount orientation previous upper)
        C' ((M).data.layers.toyCrossingCount previous)).Nonempty,
      let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
        ((M).data.layers.toyConnectionCount orientation previous upper)
        C' ((M).data.layers.toyCrossingCount previous) hLower
      ((M).data.incidence.toyCrossBonds orientation
        ((M).data.layers.toyUpperAtoms lower upper) ((M).data.layers.atomsAt lower)).card + 2 ≤
          (M).data.layers.toyConnectionCount orientation previous upper lower := by
  dsimp only
  rw [candidate_choose_previous parameters hL m hcap₁ hcap₂ hC hlarge,
    candidate_choose_upper parameters hL m hcap₁ hcap₂ hC hlarge]
  intro hLower
  rw [candidate_choose_lower parameters hL m hcap₁ hcap₂ orientation hC']
  exact candidate_totalCrossBonds_add_two_le_connectionCount
    parameters hL m hcap₁ hcap₂ orientation

end
end Boltzmann.Molecule.ToyPathSequence
