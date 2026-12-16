module

public import Boltzmann.Molecule.Definition75SmallestOAtomIntegrationEdges
public import Boltzmann.Molecule.Definition75UpperRepresentativePhaseTransport

/-!
# Proposition 7.5: exact phase-volume split at the smallest O atom

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the phase variables in (7.13)--(7.14).

This module lifts the actual non-bottom edge equivalence to a
measurable phase-coordinate equivalence and proves exact product Lebesgue
volume preservation. The two split-off phase coordinates are the source
upper edges. The remaining coordinates are indexed by the actual target
non-bottom edges, and agree with the separately constructed outgoing-boundary
phase transport on every such edge.

The final Tonelli identity concerns ordinary nonnegative phase integrals.
It does not factor singular atom kernels or establish the physical indicator
recursion. No conclusion of (7.13)--(7.16) or Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The literal phase variables integrated in (7.13), with all bottom-end
phases fixed as parameters rather than included in this carrier. -/
abbrev Definition75IntegrationPhaseConfiguration (d : ℕ) (M : RawIncidence) :=
  Definition75IntegrationEdge M → Boltzmann.PhasePoint d

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

local notation "target" => input.deletionResult.target
local notation "deletion" => input.deletionResult.deletion

/-- Separate the two actual upper phases from the target's actual remaining
integration phases through the explicit edge equivalence. -/
def nonBottomPhaseMeasurableEquiv (d : ℕ) :
    Definition75IntegrationPhaseConfiguration d source.incidence ≃ᵐ
      (Fin 2 → Boltzmann.PhasePoint d) ×
        Definition75IntegrationPhaseConfiguration d (target).incidence :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Fin 2 ⊕ Definition75IntegrationEdge (target).incidence ↦
      Boltzmann.PhasePoint d) input.nonBottomEdgeEquiv).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin 2 ⊕ Definition75IntegrationEdge (target).incidence ↦
        Boltzmann.PhasePoint d))

/-- Each first-block coordinate is its ordered literal source upper edge. -/
@[simp] theorem nonBottomPhaseMeasurableEquiv_fst
    (d : ℕ) (phases : Definition75IntegrationPhaseConfiguration d source.incidence)
    (slot : Fin 2) :
    (input.nonBottomPhaseMeasurableEquiv d phases).1 slot =
      phases (input.upperIntegrationEdgeAtSlot slot) := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : Fin 2 ⊕ Definition75IntegrationEdge (target).incidence ↦
      Boltzmann.PhasePoint d) input.nonBottomEdgeEquiv) phases (.inl slot) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin 2 ⊕ Definition75IntegrationEdge (target).incidence ↦
      Boltzmann.PhasePoint d) input.nonBottomEdgeEquiv phases
      (input.nonBottomEdgeEquiv.symm (.inl slot))
  rw [input.nonBottomEdgeEquiv.apply_symm_apply] at h
  simpa only [input.nonBottomEdgeEquiv_symm_inl] using h

/-- Each second-block coordinate uses the exact retained source preimage. -/
@[simp] theorem nonBottomPhaseMeasurableEquiv_snd
    (d : ℕ) (phases : Definition75IntegrationPhaseConfiguration d source.incidence)
    (edge : Definition75IntegrationEdge (target).incidence) :
    (input.nonBottomPhaseMeasurableEquiv d phases).2 edge =
      phases (input.integrationEdgeSource edge) := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : Fin 2 ⊕ Definition75IntegrationEdge (target).incidence ↦
      Boltzmann.PhasePoint d) input.nonBottomEdgeEquiv) phases (.inr edge) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin 2 ⊕ Definition75IntegrationEdge (target).incidence ↦
      Boltzmann.PhasePoint d) input.nonBottomEdgeEquiv phases
      (input.nonBottomEdgeEquiv.symm (.inr edge))
  rw [input.nonBottomEdgeEquiv.apply_symm_apply] at h
  simpa only [input.nonBottomEdgeEquiv_symm_inr] using h

@[simp] theorem nonBottomPhaseMeasurableEquiv_fst_zero
    (d : ℕ) (phases : Definition75IntegrationPhaseConfiguration d source.incidence) :
    (input.nonBottomPhaseMeasurableEquiv d phases).1 0 =
      phases input.firstUpperIntegrationEdge := by
  rw [input.nonBottomPhaseMeasurableEquiv_fst, input.upperIntegrationEdgeAtSlot_zero]

@[simp] theorem nonBottomPhaseMeasurableEquiv_fst_one
    (d : ℕ) (phases : Definition75IntegrationPhaseConfiguration d source.incidence) :
    (input.nonBottomPhaseMeasurableEquiv d phases).1 1 =
      phases input.secondUpperIntegrationEdge := by
  rw [input.nonBottomPhaseMeasurableEquiv_fst, input.upperIntegrationEdgeAtSlot_one]

/-- Inverse reconstruction restores each actual outgoing source phase. -/
@[simp] theorem nonBottomPhaseMeasurableEquiv_symm_upper
    (d : ℕ) (upper : Fin 2 → Boltzmann.PhasePoint d)
    (tail : Definition75IntegrationPhaseConfiguration d (target).incidence)
    (slot : Fin 2) :
    (input.nonBottomPhaseMeasurableEquiv d).symm (upper, tail)
        (input.upperIntegrationEdgeAtSlot slot) = upper slot := by
  have h := congrArg (fun pair : (Fin 2 → Boltzmann.PhasePoint d) ×
      Definition75IntegrationPhaseConfiguration d (target).incidence ↦ pair.1 slot)
    ((input.nonBottomPhaseMeasurableEquiv d).apply_symm_apply (upper, tail))
  simpa only [input.nonBottomPhaseMeasurableEquiv_fst] using h

/-- Inverse reconstruction restores each retained source phase at its exact
target integration coordinate. -/
@[simp] theorem nonBottomPhaseMeasurableEquiv_symm_retained
    (d : ℕ) (upper : Fin 2 → Boltzmann.PhasePoint d)
    (tail : Definition75IntegrationPhaseConfiguration d (target).incidence)
    (edge : Definition75IntegrationEdge (target).incidence) :
    (input.nonBottomPhaseMeasurableEquiv d).symm (upper, tail)
        (input.integrationEdgeSource edge) = tail edge := by
  have h := congrArg (fun pair : (Fin 2 → Boltzmann.PhasePoint d) ×
      Definition75IntegrationPhaseConfiguration d (target).incidence ↦ pair.2 edge)
    ((input.nonBottomPhaseMeasurableEquiv d).apply_symm_apply (upper, tail))
  simpa only [input.nonBottomPhaseMeasurableEquiv_snd] using h

/-- The phase split has Jacobian one for literal product Lebesgue volume.
No scalar or epsilon normalization is absorbed in the coordinate change. -/
theorem measurePreserving_nonBottomPhaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (input.nonBottomPhaseMeasurableEquiv d)
      (volume : Measure (Definition75IntegrationPhaseConfiguration d source.incidence))
      ((volume : Measure (Fin 2 → Boltzmann.PhasePoint d)).prod
        (volume : Measure (Definition75IntegrationPhaseConfiguration d (target).incidence))) := by
  have hindex := volume_measurePreserving_piCongrLeft
    (fun _ : Fin 2 ⊕ Definition75IntegrationEdge (target).incidence ↦
      Boltzmann.PhasePoint d) input.nonBottomEdgeEquiv
  have hsplit := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 2 ⊕ Definition75IntegrationEdge (target).incidence ↦
      Boltzmann.PhasePoint d)
  refine (hsplit.comp hindex).congr
    (input.nonBottomPhaseMeasurableEquiv d).measurable ?_
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

/-- The second integration block agrees with the full outgoing-representative
target phase assignment on every non-bottom target edge. -/
theorem nonBottomPhaseMeasurableEquiv_snd_eq_upperRepresentativePhaseTransport
    (d : ℕ) (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (edge : Definition75IntegrationEdge (target).incidence) :
    (input.nonBottomPhaseMeasurableEquiv d (fun edge ↦ phases edge.1)).2 edge =
      (deletion).upperRepresentativePhaseTransport phases edge.1 := by
  calc
    _ = phases (input.integrationEdgeRetainedSource edge).1 := by
      rw [input.nonBottomPhaseMeasurableEquiv_snd]
      rfl
    _ = (deletion).upperRepresentativePhaseTransport phases
        ((deletion).edgeMap (input.integrationEdgeRetainedSource edge).1) :=
      ((deletion).upperRepresentativePhaseTransport_retained phases
        (input.integrationEdgeRetainedSource edge)).symm
    _ = _ := congrArg ((deletion).upperRepresentativePhaseTransport phases)
      (input.edgeMap_integrationEdgeRetainedSource edge)

/-- Ordinary nonnegative Tonelli with the actual two outgoing phase variables
first and the actual target non-bottom variables second. -/
theorem lintegral_nonBottomPhase_eq_iterated
    (d : ℕ) (G : Definition75IntegrationPhaseConfiguration d source.incidence → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ phases, G phases =
      ∫⁻ upper : Fin 2 → Boltzmann.PhasePoint d,
        ∫⁻ tail : Definition75IntegrationPhaseConfiguration d (target).incidence,
          G ((input.nonBottomPhaseMeasurableEquiv d).symm (upper, tail)) := by
  letI : SigmaFinite
      (volume : Measure (Definition75IntegrationPhaseConfiguration d (target).incidence)) := by
    change SigmaFinite (Measure.pi (fun _ : Definition75IntegrationEdge (target).incidence ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Definition75IntegrationEdge (target).incidence ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
  calc
    _ = ∫⁻ pair, G ((input.nonBottomPhaseMeasurableEquiv d).symm pair)
        ∂((volume : Measure (Fin 2 → Boltzmann.PhasePoint d)).prod
          (volume : Measure (Definition75IntegrationPhaseConfiguration d (target).incidence))) := by
      simpa only [MeasurableEquiv.symm_apply_apply] using
        (input.measurePreserving_nonBottomPhaseMeasurableEquiv d).lintegral_comp_emb
          (input.nonBottomPhaseMeasurableEquiv d).measurableEmbedding
          (fun pair ↦ G ((input.nonBottomPhaseMeasurableEquiv d).symm pair))
    _ = _ := lintegral_prod
      (μ := (volume : Measure (Fin 2 → Boltzmann.PhasePoint d)))
      (ν := (volume : Measure (Definition75IntegrationPhaseConfiguration d (target).incidence))) _
      (hG.comp (input.nonBottomPhaseMeasurableEquiv d).symm.measurable).aemeasurable

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
