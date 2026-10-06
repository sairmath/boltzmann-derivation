module

public import Boltzmann.Molecule.Definition75SmallestAtomStructuralBridge
public import Boltzmann.Molecule.Definition75SmallestOAtomPhaseReindex

/-!
# Proposition 7.5: original-source phases for a kind-neutral smallest atom

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the phase variables in (7.13)--(7.14).

This module lifts the exact non-bottom phase decomposition to
either original C/O kind. Kind-only retagging preserves the original edge
carrier, bottom-end predicate, phase carrier and literal product volume.
The two first coordinates are the actual original upper edges; every tail
coordinate is the retained original edge selected by the actual deletion
map. The inverse chart reconstructs the same original phase configuration.

The structural deletion certificate remains an O-deletion of the explicitly
retagged source, and the original removed kind remains in `removedKind`.
No collision/overlap kernel equality at the removed atom, singular-kernel
factorization, strict-time replacement, physical indicator recursion or
complete identity (7.13)--(7.16) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- Kind-only retagging preserves bottom-end status on every literal edge,
including empty ends. -/
theorem retaggedSource_isBottomEnd_iff (edge : source.incidence.Edge) :
    input.retaggedSource.incidence.IsBottomEnd edge ↔
      source.incidence.IsBottomEnd edge :=
  Iff.rfl

/-- The non-bottom integration carrier is literally unchanged by retagging. -/
theorem retaggedSource_integrationEdge_eq :
    Definition75IntegrationEdge input.retaggedSource.incidence =
      Definition75IntegrationEdge source.incidence :=
  rfl

/-- Retagging preserves the full original integration-phase carrier. -/
theorem retaggedSource_integrationPhaseConfiguration_eq (d : ℕ) :
    Definition75IntegrationPhaseConfiguration d input.retaggedSource.incidence =
      Definition75IntegrationPhaseConfiguration d source.incidence :=
  rfl

/-- The original and retagged integration-phase volumes are identical,
without a scalar normalization. -/
theorem retaggedSource_integrationPhaseVolume_eq (d : ℕ) :
    (volume : Measure
      (Definition75IntegrationPhaseConfiguration d input.retaggedSource.incidence)) =
      (volume : Measure
        (Definition75IntegrationPhaseConfiguration d source.incidence)) :=
  rfl

/-- The first actual original upper edge as an integration coordinate. -/
def firstUpperIntegrationEdge : Definition75IntegrationEdge source.incidence :=
  input.toRetaggedSmallestOAtomRemovalInput.firstUpperIntegrationEdge

/-- The second actual original upper edge as an integration coordinate. -/
def secondUpperIntegrationEdge : Definition75IntegrationEdge source.incidence :=
  input.toRetaggedSmallestOAtomRemovalInput.secondUpperIntegrationEdge

/-- The first coordinate keeps the literal first upper identity of the
retagged-source structural deletion. -/
@[simp] theorem firstUpperIntegrationEdge_val :
    input.firstUpperIntegrationEdge.1 = input.deletion.site.first.upper := by
  exact congrArg (fun site ↦ site.first.upper) input.deletionResult_site.symm

/-- The second coordinate keeps the literal second upper identity of the
retagged-source structural deletion. -/
@[simp] theorem secondUpperIntegrationEdge_val :
    input.secondUpperIntegrationEdge.1 = input.deletion.site.second.upper := by
  exact congrArg (fun site ↦ site.second.upper) input.deletionResult_site.symm

/-- The first split-off edge is on the top side of the removed original atom. -/
theorem firstUpperIntegrationEdge_at_originalAtom_top :
    source.incidence.EdgeAtAtomOnSide input.currentAtom .top
      input.firstUpperIntegrationEdge.1 := by
  rw [input.firstUpperIntegrationEdge_val]
  apply (source.incidence.definition75RetagAtomToO_edgeAtAtomOnSide_iff
    input.currentAtom input.currentAtom .top input.deletion.site.first.upper).mp
  simpa only [input.deletion_site_atom, input.retaggedSource_incidence] using
    input.deletion.site.first.serial.2.1

/-- The second split-off edge is on the top side of the removed original atom. -/
theorem secondUpperIntegrationEdge_at_originalAtom_top :
    source.incidence.EdgeAtAtomOnSide input.currentAtom .top
      input.secondUpperIntegrationEdge.1 := by
  rw [input.secondUpperIntegrationEdge_val]
  apply (source.incidence.definition75RetagAtomToO_edgeAtAtomOnSide_iff
    input.currentAtom input.currentAtom .top input.deletion.site.second.upper).mp
  simpa only [input.deletion_site_atom, input.retaggedSource_incidence] using
    input.deletion.site.second.serial.2.1

/-- The ordered two upper variables retain the original source edge carrier. -/
def upperIntegrationEdgeAtSlot (slot : Fin 2) :
    Definition75IntegrationEdge source.incidence :=
  input.toRetaggedSmallestOAtomRemovalInput.upperIntegrationEdgeAtSlot slot

@[simp] theorem upperIntegrationEdgeAtSlot_zero :
    input.upperIntegrationEdgeAtSlot 0 = input.firstUpperIntegrationEdge :=
  input.toRetaggedSmallestOAtomRemovalInput.upperIntegrationEdgeAtSlot_zero

@[simp] theorem upperIntegrationEdgeAtSlot_one :
    input.upperIntegrationEdgeAtSlot 1 = input.secondUpperIntegrationEdge :=
  input.toRetaggedSmallestOAtomRemovalInput.upperIntegrationEdgeAtSlot_one

/-- The original retained integration edge selected by the target's actual
surviving-edge equivalence. -/
def integrationEdgeSource
    (edge : Definition75IntegrationEdge input.deletionTarget.incidence) :
    Definition75IntegrationEdge source.incidence :=
  input.toRetaggedSmallestOAtomRemovalInput.integrationEdgeSource edge

/-- The retained original edge maps to exactly the requested target edge. -/
@[simp] theorem edgeMap_integrationEdgeSource
    (edge : Definition75IntegrationEdge input.deletionTarget.incidence) :
    input.deletion.edgeMap (input.integrationEdgeSource edge).1 = edge.1 :=
  input.toRetaggedSmallestOAtomRemovalInput.edgeMap_integrationEdgeSource edge

/-- Exact original-source phase coordinates, separating the two actual
upper edges from the actual target non-bottom edge variables. -/
def nonBottomPhaseMeasurableEquiv (d : ℕ) :
    Definition75IntegrationPhaseConfiguration d source.incidence ≃ᵐ
      (Fin 2 → Boltzmann.PhasePoint d) ×
        Definition75IntegrationPhaseConfiguration d input.deletionTarget.incidence :=
  input.toRetaggedSmallestOAtomRemovalInput.nonBottomPhaseMeasurableEquiv d

/-- Each first-block coordinate reads its actual ordered original upper edge. -/
@[simp] theorem nonBottomPhaseMeasurableEquiv_fst
    (d : ℕ) (phases : Definition75IntegrationPhaseConfiguration d source.incidence)
    (slot : Fin 2) :
    (input.nonBottomPhaseMeasurableEquiv d phases).1 slot =
      phases (input.upperIntegrationEdgeAtSlot slot) :=
  input.toRetaggedSmallestOAtomRemovalInput.nonBottomPhaseMeasurableEquiv_fst
    d phases slot

/-- Each tail coordinate reads its exact retained original source edge. -/
@[simp] theorem nonBottomPhaseMeasurableEquiv_snd
    (d : ℕ) (phases : Definition75IntegrationPhaseConfiguration d source.incidence)
    (edge : Definition75IntegrationEdge input.deletionTarget.incidence) :
    (input.nonBottomPhaseMeasurableEquiv d phases).2 edge =
      phases (input.integrationEdgeSource edge) :=
  input.toRetaggedSmallestOAtomRemovalInput.nonBottomPhaseMeasurableEquiv_snd
    d phases edge

@[simp] theorem nonBottomPhaseMeasurableEquiv_fst_zero
    (d : ℕ) (phases : Definition75IntegrationPhaseConfiguration d source.incidence) :
    (input.nonBottomPhaseMeasurableEquiv d phases).1 0 =
      phases input.firstUpperIntegrationEdge :=
  input.toRetaggedSmallestOAtomRemovalInput.nonBottomPhaseMeasurableEquiv_fst_zero
    d phases

@[simp] theorem nonBottomPhaseMeasurableEquiv_fst_one
    (d : ℕ) (phases : Definition75IntegrationPhaseConfiguration d source.incidence) :
    (input.nonBottomPhaseMeasurableEquiv d phases).1 1 =
      phases input.secondUpperIntegrationEdge :=
  input.toRetaggedSmallestOAtomRemovalInput.nonBottomPhaseMeasurableEquiv_fst_one
    d phases

/-- The inverse chart writes each ordered upper phase at the same original
upper edge used by the forward chart. -/
@[simp] theorem nonBottomPhaseMeasurableEquiv_symm_upper
    (d : ℕ) (upper : Fin 2 → Boltzmann.PhasePoint d)
    (tail : Definition75IntegrationPhaseConfiguration d input.deletionTarget.incidence)
    (slot : Fin 2) :
    (input.nonBottomPhaseMeasurableEquiv d).symm (upper, tail)
        (input.upperIntegrationEdgeAtSlot slot) = upper slot :=
  input.toRetaggedSmallestOAtomRemovalInput.nonBottomPhaseMeasurableEquiv_symm_upper
    d upper tail slot

/-- The inverse chart writes a target phase at its exact retained original
edge, without replacing that identity by a cardinality index. -/
@[simp] theorem nonBottomPhaseMeasurableEquiv_symm_retained
    (d : ℕ) (upper : Fin 2 → Boltzmann.PhasePoint d)
    (tail : Definition75IntegrationPhaseConfiguration d input.deletionTarget.incidence)
    (edge : Definition75IntegrationEdge input.deletionTarget.incidence) :
    (input.nonBottomPhaseMeasurableEquiv d).symm (upper, tail)
        (input.integrationEdgeSource edge) = tail edge :=
  input.toRetaggedSmallestOAtomRemovalInput.nonBottomPhaseMeasurableEquiv_symm_retained
    d upper tail edge

/-- Original-source phase splitting preserves literal product Lebesgue
volume for either original removed kind. -/
theorem measurePreserving_nonBottomPhaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (input.nonBottomPhaseMeasurableEquiv d)
      (volume : Measure (Definition75IntegrationPhaseConfiguration d source.incidence))
      ((volume : Measure (Fin 2 → Boltzmann.PhasePoint d)).prod
        (volume : Measure
          (Definition75IntegrationPhaseConfiguration d input.deletionTarget.incidence))) :=
  input.toRetaggedSmallestOAtomRemovalInput.measurePreserving_nonBottomPhaseMeasurableEquiv d

/-- The target non-bottom tuple agrees with the outgoing-boundary transport
of the full original source phases. Its deletion is explicitly retagged. -/
theorem nonBottomPhaseMeasurableEquiv_snd_eq_upperRepresentativePhaseTransport
    (d : ℕ) (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (edge : Definition75IntegrationEdge input.deletionTarget.incidence) :
    (input.nonBottomPhaseMeasurableEquiv d (fun edge ↦ phases edge.1)).2 edge =
      input.deletion.upperRepresentativePhaseTransport phases edge.1 :=
  input.toRetaggedSmallestOAtomRemovalInput.nonBottomPhaseMeasurableEquiv_snd_eq_upperRepresentativePhaseTransport
    d phases edge

/-- Ordinary nonnegative phase Tonelli with the same original-source
integrand reconstructed through the inverse chart. No singular kernel is
identified across the changed removed-atom kind. -/
theorem lintegral_nonBottomPhase_eq_iterated
    (d : ℕ) (G : Definition75IntegrationPhaseConfiguration d source.incidence → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ phases, G phases =
      ∫⁻ upper : Fin 2 → Boltzmann.PhasePoint d,
        ∫⁻ tail : Definition75IntegrationPhaseConfiguration d input.deletionTarget.incidence,
          G ((input.nonBottomPhaseMeasurableEquiv d).symm (upper, tail)) :=
  input.toRetaggedSmallestOAtomRemovalInput.lintegral_nonBottomPhase_eq_iterated
    d G hG

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
