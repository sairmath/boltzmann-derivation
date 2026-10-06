module

public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Original E-star integer normalization under incidence isomorphism

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.7 and 3.22,
printed pages 25--27 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
printed pages 64--67. These are explicit bridges for the existing carriers,
not a replacement definition or a termwise inference from total mass.
Actual physical labels, initial-link boundary choices, signed atom clocks,
whole strict D, original minus shifts and the E-star normalization remain.
The associated-integral conclusions are regular-only and integrate all
bottom ends. No unrestricted Delta, physical-prescription or full
Proposition 7.5 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidenceIso

open Classical

noncomputable section

variable {source target : RawIncidence}

/-- The original integer exponent is invariant under exact carrier renaming,
including arbitrary fixed ends. Its actual E-star carrier is retained. -/
theorem definition73AssociatedEpsilonExponent_eq
    (iso : RawIncidenceIso source target) (d : ℕ) :
    definition73AssociatedEpsilonExponent d source =
      definition73AssociatedEpsilonExponent d target := by
  let edges : {edge // edge ∈ source.starEdges} ≃ {edge // edge ∈ target.starEdges} :=
    Equiv.subtypeEquiv iso.edgeEquiv (by
      intro edge
      simp only [source.mem_starEdges, target.mem_starEdges, iso.edgeForm_map])
  have count : source.starEdges.card = target.starEdges.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr edges
  unfold definition73AssociatedEpsilonExponent
  rw [← count, iso.atomNumber_eq]

/-- The exact real-diameter integer-power prefactor is invariant, without
positivity, fullness, dimension or well-formedness assumptions. -/
theorem definition73AssociatedEpsilonFactor_eq
    (iso : RawIncidenceIso source target) (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d source epsilon =
      definition73AssociatedEpsilonFactor d target epsilon :=
  congrArg (fun exponent : ℤ => epsilon ^ exponent)
    (iso.definition73AssociatedEpsilonExponent_eq d)

end

end Boltzmann.Molecule.RawIncidenceIso
