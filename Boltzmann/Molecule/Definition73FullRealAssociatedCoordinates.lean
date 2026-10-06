module

public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment

/-!
# Full-molecule associated coordinates with all real atom times

Locked source: arXiv:2408.07818v3, Definition 7.3, equation (7.6),
printed page 64, and the full-molecule setting of Proposition 7.5,
printed pages 65--67. Fullness identifies the actual star-edge carrier
with all literal edges. The existing phase equivalence is lifted here
with the identity on the complete real atom-time carrier.

This is distinct from the existing associated-variable lift with NNReal
times. No inclusion into a nonnegative orthant, clamping, chronological
restriction or domain indicator occurs. The time function is unchanged
in both directions, including at negative real coordinates.

The exact existing real associated Lebesgue volume is transported to
all-edge phase volume times the same real atom-time volume. The scalar is
one; no epsilon prefactor or other normalization is inserted. Fullness
does not remove bottom or empty ends. These are coordinate and ordinary
volume identities only, not a new joint measure, associated operator,
singular Delta identity, physical conclusion or endpoint replacement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Replace the full molecule's actual star-edge phases by all edge phases,
keeping every original real atom-time coordinate literally unchanged. -/
def definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (hfull : M.IsFull) :
    Definition73RealAssociatedVariables d M ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d M :=
  MeasurableEquiv.prodCongr
    (definition73FullStarPhaseMeasurableEquiv hfull d)
    (MeasurableEquiv.refl (Definition73RealAtomTimes M))

/-- The forward chart uses precisely the existing full phase equivalence
and the original complete real-time function. -/
theorem definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_apply
    (hfull : M.IsFull) (input : Definition73RealAssociatedVariables d M) :
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input =
      (definition73FullStarPhaseMeasurableEquiv hfull d input.1, input.2) := rfl

/-- The inverse reads the phase at each star edge's literal edge identity
and retains the entire real-time function without conversion or restriction. -/
theorem definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_symm_apply
    (hfull : M.IsFull) (input : Definition73AllEdgeRealAssociatedVariables d M) :
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm input =
      ((fun edge : Definition73StarEdge M ↦ input.1 edge.1), input.2) := rfl

/-- The genuine full-real-time associated volume is sent to all-edge phase
volume times the same real atom-time volume, with no normalizing factor. -/
theorem measurePreserving_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (hfull : M.IsFull) :
    MeasurePreserving
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull)
      (definition73RealAssociatedLebesgueVolume d M)
      ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (definition73RealAtomTimeLebesgueVolume M)) := by
  unfold definition73RealAssociatedLebesgueVolume
  exact (measurePreserving_definition73FullStarPhaseMeasurableEquiv hfull d).prod
    (MeasurePreserving.id (definition73RealAtomTimeLebesgueVolume M))

end

end Boltzmann.Molecule
