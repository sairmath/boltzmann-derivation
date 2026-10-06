module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateCrossBondUnique
public import Boltzmann.Molecule.Cutting.ToyPathCandidateFacts
public import Boltzmann.Molecule.Cutting.ToyLayerEndpoints
public import Boltzmann.Molecule.Cutting.ToyNoTwoEndpoints

/-!
# NoTwoOvSegments on the actual native path candidate

The original layer forests and proved crossing-bond endpoint uniqueness
give injectivity of the complete original unordered endpoint map. The
existing C-incidence and path certificate then give NoTwoOvSegments on
this same native equation-(5.88) candidate. The size assumption excludes
the actual two-line single-atom exception. This concrete construction is
not a proof of Proposition 10.4 for arbitrary molecules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

noncomputable section

/-- The actual native two-layer path candidate satisfies the original
NoTwoOvSegments predicate, with no supplied endpoint or NoTwo certificate. -/
theorem candidate_noTwoOvSegments
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) (hm : 1 ≤ m) :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.NoTwoOvSegments := by
  let M := candidate parameters hL m hcap₁ hcap₂
  apply M.data.incidence.toy_noTwoOvSegments_of_endpoints_injective
    M.wellFormed.linePathWellFormed (candidate_C parameters hL m hcap₁ hcap₂)
    M.wellFormed.bondOrientation
  exact M.data.layers.toy_endpoints_injective_of_layer_forests
    M.wellFormed.bondOrientation M.wellFormed.layerWellFormed.parentLayersMonotone
    (candidate_layer_forest parameters hL m hcap₁ hcap₂ M.wellFormed.bondOrientation)
    (candidate_cross_parentVia_unique parameters hL m hcap₁ hcap₂ hm)

end

end Boltzmann.Molecule.ToyPathSequence
