module

public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation411

/-!
# Equations (4.9), (4.13) and (4.16) on almost-everywhere realizations

Locked source: arXiv:2408.07818v3, Section 4.3, equations (4.9) and
(4.13)-(4.16), printed pages 37-38.

The telescoping identity of (4.13), the identification of each telescoping
difference with a propagated error-operator term through equation (4.11),
and the resulting error sector density of (4.16) are restated on
`Definition48SectorAEDynamics`.  Every proof is the present one; only the
transport lemmas of `TruncatedCorrelationAE.lean` and the equation-(4.11)
theorem of `TruncatedCorrelationAEEquation411.lean` are used.

Equation (4.9) and the positive/signed compatibility are stated on the
repaired records in the same form as the present ones.  Not claimed: no
realization is constructed, (4.9) is not proved, and Propositions 4.5 and
4.7 are not proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory ModifiedDynamicsAERealization
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace Definition48SectorAEDynamics

variable {d N : ℕ} {parameters : Definition48Parameters}

/-- One more ordered factor is applied on the left, as required after
equation (4.13). -/
theorem truncatedSignedSectorDensity_succ
    (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) (i : Fin parameters.L) :
    dynamics.truncatedSignedSectorDensity initial ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ =
      dynamics.truncatedTransport (definition48PositiveLayerOfFin i)
        (dynamics.truncatedSignedSectorDensity initial (definition48PreviousLayerOfFin i)) :=
  rfl

/-- The positive E-transport at an arbitrary time, used in (4.9). -/
def extendedPositiveTransportAt (dynamics : Definition48SectorAEDynamics d N parameters)
    (t : ℝ≥0) (density : Statistical.ConfigurationDensity d N) :
    Statistical.ConfigurationDensity d N :=
  dynamics.extended.flowOperatorENNReal t density

/-- Equation (4.9) on the repaired records: the almost-everywhere O/E
comparison of the transported initial law, and the E-semigroup iteration. -/
def Equation49 {originalBound : ℝ} (dynamics : Definition48SectorAEDynamics d N parameters)
    (original : OriginalHardSphereFlowCertificate d N parameters.epsilon originalBound)
    (initial : Definition48InitialSectorDensity d N) : Prop :=
  Statistical.originalEvolvedSectorDensity original parameters.finalTime initial.positive
      =ᵐ[volume] dynamics.extendedPositiveTransportAt parameters.finalTime initial.positive ∧
    dynamics.extendedPositiveTransportAt parameters.finalTime initial.positive =
      definition48IterateOperator dynamics.extendedPositiveTransport parameters.L
        initial.positive

/-- The raw telescoping remainder in the first equality of (4.13). -/
def telescopingRemainder (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) :
    Definition48IntegrableSectorDensity d N := by
  let term : Fin parameters.L → Definition48IntegrableSectorDensity d N :=
    fun i => definition48DensitySub
      (definition48IterateOperator dynamics.extendedTransport (parameters.L - i.1)
        (dynamics.truncatedSignedSectorDensity initial (definition48PreviousLayerOfFin i)))
      (definition48IterateOperator dynamics.extendedTransport (parameters.L - (i.1 + 1))
        (dynamics.truncatedSignedSectorDensity initial ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩))
  exact
    { toFun := fun z => ∑ i : Fin parameters.L, term i z
      integrable := integrable_finsetSum Finset.univ fun i _ => (term i).integrable }

/-- The first line of equation (4.13). -/
def Equation413Telescoping (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) : Prop :=
  definition48IterateOperator dynamics.extendedTransport parameters.L initial.signed =
    definition48DensityAdd
      (dynamics.truncatedSignedSectorDensity initial parameters.terminalLayer)
      (dynamics.telescopingRemainder initial)

/-- The first line of (4.13) is a finite telescoping identity. -/
theorem equation413Telescoping_proved (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) :
    dynamics.Equation413Telescoping initial := by
  apply Definition48IntegrableSectorDensity.ext
  intro z
  let sequence : Definition48LayerIndex parameters.L → ℝ := fun layer =>
    definition48IterateOperator dynamics.extendedTransport (parameters.L - layer.1)
      (dynamics.truncatedSignedSectorDensity initial layer) z
  have htelescope := definition48_sum_fin_telescope parameters.L sequence
  have hzero : sequence ⟨0, Nat.zero_lt_succ parameters.L⟩ =
      definition48IterateOperator dynamics.extendedTransport parameters.L initial.signed z :=
    rfl
  have hterminal' : sequence ⟨parameters.L, Nat.lt_succ_self parameters.L⟩ =
      dynamics.truncatedSignedSectorDensity initial parameters.terminalLayer z := by
    simp [sequence, Definition48Parameters.terminalLayer]
  have hremainder : dynamics.telescopingRemainder initial z =
      Finset.univ.sum (fun i : Fin parameters.L =>
        sequence (Fin.castSucc i) - sequence (Fin.succ i)) := rfl
  change definition48IterateOperator dynamics.extendedTransport parameters.L initial.signed z =
    dynamics.truncatedSignedSectorDensity initial parameters.terminalLayer z +
      dynamics.telescopingRemainder initial z
  rw [hremainder, htelescope, hzero, hterminal']
  ring

/-- The compatibility between the nonnegative fiber sums and their integrable
signed realizations, on the repaired records. -/
structure PositiveSignedCompatibility (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) : Prop where
  truncated_pointwise : ∀ (ell : Definition48LayerIndex parameters.L)
    (z : Boltzmann.Configuration d N),
    dynamics.truncatedPositiveSectorDensity initial ell z ≠ ⊤ ∧
      dynamics.truncatedSignedSectorDensity initial ell z =
        (dynamics.truncatedPositiveSectorDensity initial ell z).toReal
  extended_pointwise : ∀ (n : ℕ), n ≤ parameters.L → ∀ z : Boltzmann.Configuration d N,
    definition48IterateOperator dynamics.extendedPositiveTransport n initial.positive z ≠ ⊤ ∧
      definition48IterateOperator dynamics.extendedTransport n initial.signed z =
        (definition48IterateOperator dynamics.extendedPositiveTransport n
          initial.positive z).toReal

/-- The Proposition-4.7 and integrability inputs of the second line of (4.13)
and of (4.16), on the repaired records. -/
structure DecompositionBoundary (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) : Prop where
  comparison : ∀ ell : Definition48PositiveLayerIndex parameters.L,
    Proposition47AEClaim (dynamics.domainContext ell) (dynamics.truncated ell)
  errorRestriction : ∀ i : Fin parameters.L,
    dynamics.ErrorRestrictionIntegrability (definition48PositiveLayerOfFin i)
      (dynamics.truncatedSignedSectorDensity initial (definition48PreviousLayerOfFin i))

/-- The `ell`th signed summand in (4.16), indexed by `i = ell - 1`. -/
def errorSectorSummand (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : dynamics.DecompositionBoundary initial) (i : Fin parameters.L) :
    Definition48IntegrableSectorDensity d N :=
  definition48IterateOperator dynamics.extendedTransport (parameters.L - (i.1 + 1))
    (dynamics.errorTransport (definition48PositiveLayerOfFin i)
      (dynamics.truncatedSignedSectorDensity initial (definition48PreviousLayerOfFin i))
      (boundary.errorRestriction i))

/-- Equation (4.11) identifies each telescoping difference in (4.13) with the
corresponding propagated error-operator term. -/
theorem telescopingTerm_eq_errorSectorSummand
    (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : dynamics.DecompositionBoundary initial) (i : Fin parameters.L) :
    definition48DensitySub
        (definition48IterateOperator dynamics.extendedTransport (parameters.L - i.1)
          (dynamics.truncatedSignedSectorDensity initial (definition48PreviousLayerOfFin i)))
        (definition48IterateOperator dynamics.extendedTransport (parameters.L - (i.1 + 1))
          (dynamics.truncatedSignedSectorDensity initial ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)) =
      dynamics.errorSectorSummand initial boundary i := by
  let layer := definition48PositiveLayerOfFin i
  let previous := definition48PreviousLayerOfFin i
  let density := dynamics.truncatedSignedSectorDensity initial previous
  let errorAnalytic := boundary.errorRestriction i
  let errorDensity := dynamics.errorTransport layer density errorAnalytic
  let k := parameters.L - (i.1 + 1)
  have hexponent : parameters.L - i.1 = k + 1 := by
    dsimp only [k]
    omega
  have h411 : dynamics.extendedTransport density =
      definition48DensityAdd (dynamics.truncatedTransport layer density) errorDensity :=
    dynamics.equation411Claim_of_proposition47AE layer (boundary.comparison layer) density
      errorAnalytic
  have hnext : dynamics.truncatedSignedSectorDensity initial ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ =
      dynamics.truncatedTransport layer density :=
    dynamics.truncatedSignedSectorDensity_succ initial i
  change definition48DensitySub
      (definition48IterateOperator dynamics.extendedTransport (parameters.L - i.1) density)
      (definition48IterateOperator dynamics.extendedTransport k
        (dynamics.truncatedSignedSectorDensity initial ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)) =
    definition48IterateOperator dynamics.extendedTransport k errorDensity
  rw [hexponent, definition48IterateOperator_succ_right, h411,
    dynamics.iterateExtendedTransport_add, hnext]
  apply Definition48IntegrableSectorDensity.ext
  intro z
  simp only [definition48DensitySub_apply, definition48DensityAdd_apply]
  ring

/-- Equation (4.16), the signed error sector density at `t_fin`. -/
def errorSectorDensity (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : dynamics.DecompositionBoundary initial) :
    Definition48IntegrableSectorDensity d N where
  toFun := fun z => ∑ i : Fin parameters.L, dynamics.errorSectorSummand initial boundary i z
  integrable := integrable_finsetSum Finset.univ fun i _ =>
    (dynamics.errorSectorSummand initial boundary i).integrable

theorem equation416 (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : dynamics.DecompositionBoundary initial) (z : Boltzmann.Configuration d N) :
    dynamics.errorSectorDensity initial boundary z =
      ∑ i : Fin parameters.L, dynamics.errorSectorSummand initial boundary i z :=
  rfl

/-- The two sums printed in equation (4.13) agree term by term. -/
theorem telescopingRemainder_eq_errorSectorDensity
    (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : dynamics.DecompositionBoundary initial) :
    dynamics.telescopingRemainder initial = dynamics.errorSectorDensity initial boundary := by
  apply Definition48IntegrableSectorDensity.ext
  intro z
  change (∑ i : Fin parameters.L,
      definition48DensitySub
        (definition48IterateOperator dynamics.extendedTransport (parameters.L - i.1)
          (dynamics.truncatedSignedSectorDensity initial (definition48PreviousLayerOfFin i)))
        (definition48IterateOperator dynamics.extendedTransport (parameters.L - (i.1 + 1))
          (dynamics.truncatedSignedSectorDensity initial
            ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)) z) =
    ∑ i : Fin parameters.L, dynamics.errorSectorSummand initial boundary i z
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun density : Definition48IntegrableSectorDensity d N => density z)
    (dynamics.telescopingTerm_eq_errorSectorSummand initial boundary i)

/-- The final equality in (4.13) on the repaired records. -/
def Equation413 (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : dynamics.DecompositionBoundary initial) : Prop :=
  definition48IterateOperator dynamics.extendedTransport parameters.L initial.signed =
    definition48DensityAdd
      (dynamics.truncatedSignedSectorDensity initial parameters.terminalLayer)
      (dynamics.errorSectorDensity initial boundary)

/-- **Equation (4.13)** on the repaired records, from the telescoping
identity and the equation-(4.11) comparison stored in `boundary`. -/
theorem equation413_proved (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : dynamics.DecompositionBoundary initial) :
    dynamics.Equation413 initial boundary := by
  unfold Equation413
  rw [← dynamics.telescopingRemainder_eq_errorSectorDensity initial boundary]
  exact dynamics.equation413Telescoping_proved initial

end Definition48SectorAEDynamics

end

end Boltzmann.HardSphere
