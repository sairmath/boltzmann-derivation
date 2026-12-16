module

public import Boltzmann.Estimates.Section92ErrorProposition98

/-!
# The P9.8 common prefactor at a fixed numerical payment width

The uniform-time (UT) payment connection: the published P9.8 factories
(`Section92ErrorProposition98`) take an arbitrary `PositiveLayerWidth`, so
their epsilon threshold contains the inverse of whichever width is
supplied. Instantiating that width at one fixed numerical `Delta` gives
the payment interface used by the fixed-Delta budget: the threshold is
now uniform over the actual parameter record and its physical layer
width, and every projected-clock volume is the Delta-width domain. No
original molecule, F-error qualification, cluster cap or corrected rho is
changed; the physical-width form is recovered at
`Delta = parameters.tau.1`. This module does not assert the
uniform-in-final-time I1 or I4 contract and proves no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintProposition98FixedDeltaPayment

open Classical MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

/-- The natural-family P9.8 prefactor at the fixed numerical payment width
`Delta`: one uniform threshold (with the numerical `Delta⁻¹`), the same B
per source, and the Delta-width projected-clock volume bounds. -/
theorem naturalFamily_fixedDelta_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (Delta : ℝ) (DeltaPositive : 0 < Delta) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (Delta : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          (source.ExactIsFRepresentative (parameters.fParameters ell) ∨
            source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ velocity : source.molecule.data.incidence.Edge → Velocity d,
                (∀ edge, ‖velocity edge‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                (∀ atom : source.molecule.data.incidence.Atom,
                  ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                    ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
                    ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                      ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
                (∀ atom : source.molecule.data.incidence.Atom,
                  source.molecule.data.incidence.atomKind atom = .O →
                  ∀ slot : Fin 2, velocity ((presentations atom).bottomEdgeAtSlot slot) =
                    velocity ((presentations atom).topEdgeAtSlot slot)) →
                (∏ atom : source.molecule.data.incidence.Atom,
                  (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
                    velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
                  B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                    ‖velocity edge‖ ^ 2)) ∧
              ∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  source.molecule.data.layers
                    (⟨⟨Delta, DeltaPositive.le⟩, DeltaPositive⟩ : PositiveLayerWidth) omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * Delta) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) :=
  Section92ErrorProposition98.naturalFamily_fixedWidth_common_prefactor
    d layers Gamma dimension (⟨⟨Delta, DeltaPositive.le⟩, DeltaPositive⟩ : PositiveLayerWidth) Cv

/-- The bounded-error P9.8 prefactor at the fixed numerical payment width
`Delta`, on the genuine bounded error family. -/
theorem boundedError_fixedDelta_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (Delta : ℝ) (DeltaPositive : 0 < Delta) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (Delta : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ velocity : source.molecule.data.incidence.Edge → Velocity d,
                (∀ edge, ‖velocity edge‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                (∀ atom : source.molecule.data.incidence.Atom,
                  ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                    ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
                    ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                      ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
                (∀ atom : source.molecule.data.incidence.Atom,
                  source.molecule.data.incidence.atomKind atom = .O →
                  ∀ slot : Fin 2, velocity ((presentations atom).bottomEdgeAtSlot slot) =
                    velocity ((presentations atom).topEdgeAtSlot slot)) →
                (∏ atom : source.molecule.data.incidence.Atom,
                  (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
                    velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
                  B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                    ‖velocity edge‖ ^ 2)) ∧
              ∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  source.molecule.data.layers
                    (⟨⟨Delta, DeltaPositive.le⟩, DeltaPositive⟩ : PositiveLayerWidth) omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * Delta) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) :=
  Section92ErrorProposition98.boundedError_fixedWidth_common_prefactor
    d layers Gamma dimension (⟨⟨Delta, DeltaPositive.le⟩, DeltaPositive⟩ : PositiveLayerWidth) Cv

end
end Boltzmann.Estimates.BlueprintProposition98FixedDeltaPayment
