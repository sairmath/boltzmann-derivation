module

public import Boltzmann.Molecule.Section10.InitialLinkReplacementFamily

/-!
# Transporting the new replacement through a vertex enumeration

Source: Proposition 10.1, printed page 96. Consecutive indices in a finite
enumeration are transported to the supported physical lines. Literal new
pairs, neighbor counts and loop exclusion commute with this bijection.
No old-to-new edge isomorphism is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10.InitialLinkReplacement

noncomputable section

attribute [local instance] Classical.decEq

variable {V W : Type*} [Fintype V] [Fintype W]

theorem neighbors_map_equiv (candidate : InitialLinkReplacement V)
    (labels : V ≃ W) (vertex : V) :
    initialLinkNeighbors (candidate.pairs.image (Sym2.map labels)) (labels vertex) =
      (initialLinkNeighbors candidate.pairs vertex).image labels := by
  ext target
  obtain ⟨neighbor, rfl⟩ := labels.surjective target
  rw [mem_initialLinkNeighbors]
  change Sym2.map labels (Sym2.mk vertex neighbor) ∈
    candidate.pairs.image (Sym2.map labels) ↔ _
  simp only [Finset.mem_image, (Sym2.map.injective labels.injective).eq_iff,
    labels.injective.eq_iff, exists_eq_right, mem_initialLinkNeighbors]

/-- Transport the NEW pair carrier through a bijective vertex enumeration.
No equivalence with any original forest edge carrier is asserted. -/
def relabel (candidate : InitialLinkReplacement V) (labels : V ≃ W) :
    InitialLinkReplacement W where
  pairs := candidate.pairs.image (Sym2.map labels)
  loopFree := by
    intro pair belongs
    obtain ⟨source, incident, rfl⟩ := Finset.mem_image.mp belongs
    exact fun diagonal => candidate.loopFree source incident
      ((Sym2.isDiag_map labels.injective).mp diagonal)
  degree := by
    intro target
    obtain ⟨vertex, rfl⟩ := labels.surjective target
    rw [candidate.neighbors_map_equiv labels vertex,
      Finset.card_image_of_injective _ labels.injective]
    exact candidate.degree vertex

end

end Boltzmann.Molecule.Section10.InitialLinkReplacement
