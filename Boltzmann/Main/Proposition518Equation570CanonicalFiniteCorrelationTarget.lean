module

public import Boltzmann.Main.Proposition518Equation570CumulantDependencyOverride

/-!
# Canonical finite-carrier target for equation (5.70)

## Source map and construction

Equation (5.70) on printed page 54 has the zero-time correlation
`f (0, z_Q)` as its target on each finite particle carrier `Q` satisfying the
paper cap `Q.card ≤ parameters.A 0`.  The definition below is total on every
finite `Q`; only its paper interpretation is restricted by that cap.  Its
proof on printed page 55 first writes the canonical carrier `[s]` through the
initial factorial series in equations (5.74)--(5.75), then applies
inclusion-exclusion and the Penrose regrouping in equations (5.76)--(5.79).
Equation (1.11) is the corresponding exact grand-canonical correlation series.

The existing `Proposition325Dependencies.correlation` is defined only on the
literal one-based paper carrier `[s]`.  This module extends its zero-time
values to an `Equation570CumulantFamily` on every finite natural-number
carrier.  A carrier `Q` is increasingly enumerated by `Fin Q.card`; the
existing one-based/zero-based equivalence then supplies the canonical sector
coordinates.  This choice is deterministic and uses no arbitrary finite-set
equivalence.

On the literal carrier `[s]`, the increasing enumeration is exactly the
existing one-based coordinate convention.  The resulting compatibility
theorem is therefore pointwise and needs no permutation-invariance premise.
Under an existing `MatchesOriginalFlow` witness, its `ENNReal.ofReal` image is
almost everywhere the literal zero-time initial factorial series.  That
second statement deliberately retains the almost-everywhere strength of the
existing zero-time representation.

An arbitrary equivalence between two finite carriers need not preserve their
increasing orders.  Its discrepancy is a finite coordinate permutation.
`Equation570ZeroBasedCorrelationEquivariant` records exactly the missing
sector-permutation premise, in a cross-`Fin` form that avoids hidden dependent
casts.  Conditional on that premise, the canonical target is natural under
every finite-carrier equivalence.

## Scope and nonclaims

The equivariance predicate is not constructed here.  Symmetry of the initial
sector densities alone does not provide a permutation-invariance theorem for
`Proposition325Dependencies.correlation` or for the generated original flow.
The almost-everywhere initial-series bridge is not upgraded to a pointwise
identity or used to choose a new representative.

This module constructs no raw Penrose family, bounded raw expansion, or
ambient-to-local lift, and proves no locality statement.  Supplying this
target to the dependency override does not make equation (3.15) automatic:
the exact pointwise zero-target compatibility premise remains necessary.  It
also proves neither `target ∅ = 1` nor any empty-carrier normalization; the
dependency override requires that normalization separately.  No unconditional
full equation (5.79), printed equation (5.81), complete equation (5.82),
Proposition 5.18, estimate, rate, or Theorem 1 follows.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private def equation570CanonicalTargetPaperParticleLabelOrderIsoFin
    (s : ℕ) : PaperParticleLabel s ≃o Fin s where
  toEquiv := paperParticleLabelEquivFin s
  map_rel_iff' := by
    intro first second
    change first.1 - 1 ≤ second.1 - 1 ↔ first.1 ≤ second.1
    have hfirst := Finset.mem_Icc.mp first.2
    have hsecond := Finset.mem_Icc.mp second.2
    omega

private theorem
    equation570CanonicalTarget_orderIsoOfFin_paperParticleLabelSet_apply
    (s : ℕ) (i : Fin s) :
    (paperParticleLabelSet s).orderIsoOfFin
        (by simp [paperParticleLabelSet, Nat.card_Icc]) i =
      finToPaperParticleLabel i := by
  have hauto := Fin.coe_orderIso_apply
    (((paperParticleLabelSet s).orderIsoOfFin
        (by simp [paperParticleLabelSet, Nat.card_Icc])).trans
      (equation570CanonicalTargetPaperParticleLabelOrderIsoFin s)) i
  apply (equation570CanonicalTargetPaperParticleLabelOrderIsoFin s).injective
  have hright : equation570CanonicalTargetPaperParticleLabelOrderIsoFin s
      (finToPaperParticleLabel i) = i :=
    (paperParticleLabelEquivFin s).apply_symm_apply i
  rw [hright]
  apply Fin.ext
  exact hauto

private def equation570CanonicalTargetFinConfiguration
    {d : ℕ} (Q : Finset ℕ) (z : LabelConfiguration d Q) :
    Boltzmann.Configuration d Q.card :=
  fun i => z (Q.orderIsoOfFin rfl i)

private def equation570CanonicalTargetZeroBasedCorrelation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (s : ℕ) (z : Boltzmann.Configuration d s) : ℝ :=
  data.correlation s 0 ((paperConfigurationMeasurableEquiv d s).symm z)

/-- Extend the real zero-time canonical-sector correlation to every finite
natural-number carrier by its increasing enumeration. -/
noncomputable def equation570CanonicalCorrelationTarget
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Equation570CumulantFamily d :=
  fun Q z => equation570CanonicalTargetZeroBasedCorrelation data Q.card
    (equation570CanonicalTargetFinConfiguration Q z)

private theorem
    equation570CanonicalTargetZeroBasedCorrelation_apply_eq_of_heq
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    {first second : ℕ} (h : first = second)
    {zFirst : Boltzmann.Configuration d first}
    {zSecond : Boltzmann.Configuration d second}
    (hz : HEq zFirst zSecond) :
    equation570CanonicalTargetZeroBasedCorrelation data first zFirst =
      equation570CanonicalTargetZeroBasedCorrelation data second zSecond := by
  cases h
  exact congrArg
    (equation570CanonicalTargetZeroBasedCorrelation data first) (eq_of_heq hz)

/-- On the literal paper carrier, increasing enumeration recovers the
existing one-based zero-time correlation pointwise. -/
theorem equation570CanonicalCorrelationTarget_paperParticleLabelSet
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (s : ℕ) (z : PaperConfiguration d s) :
    equation570CanonicalCorrelationTarget data
        (paperParticleLabelSet s) z =
      data.correlation s 0 z := by
  unfold equation570CanonicalCorrelationTarget
  have hcard : (paperParticleLabelSet s).card = s := by
    simp [paperParticleLabelSet, Nat.card_Icc]
  rw [show data.correlation s 0 z =
      equation570CanonicalTargetZeroBasedCorrelation data s
        (paperConfigurationToConfiguration z) by
    simp [equation570CanonicalTargetZeroBasedCorrelation,
      paperConfigurationToConfiguration]]
  apply
    equation570CanonicalTargetZeroBasedCorrelation_apply_eq_of_heq data hcard
  apply (Fin.heq_fun_iff hcard).2
  intro i
  unfold equation570CanonicalTargetFinConfiguration
  rw [paperConfigurationToConfiguration_apply]
  congr 1
  let j : Fin s := ⟨i.1, by omega⟩
  change (paperParticleLabelSet s).orderIsoOfFin rfl i =
    finToPaperParticleLabel j
  calc
    (paperParticleLabelSet s).orderIsoOfFin rfl i =
        (paperParticleLabelSet s).orderIsoOfFin hcard j := by
      apply Subtype.ext
      rfl
    _ = finToPaperParticleLabel j :=
      equation570CanonicalTarget_orderIsoOfFin_paperParticleLabelSet_apply s j

/-- Under the existing original-flow match, the canonical target on `[s]`
agrees almost everywhere, after `ENNReal.ofReal`, with the literal zero-time
initial factorial series. -/
theorem
    ofReal_equation570CanonicalCorrelationTarget_paper_ae_eq_initialSeries
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (s : ℕ) :
    (fun z : Boltzmann.Configuration d s =>
      ENNReal.ofReal
        (equation570CanonicalCorrelationTarget data
          (paperParticleLabelSet s)
          ((paperConfigurationMeasurableEquiv d s).symm z))) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s =>
        correlationRescaling d parameters.epsilon s *
          ∑' n : ℕ, inverseFactorial n *
            ∫⁻ zTail : Boltzmann.Configuration d n,
              initialSectorDensity parameters.epsilon
                initial.oneParticleDensity
                (appendConfiguration z zTail) ∂volume := by
  have hseries :=
    rescaledCorrelation_originalGrandCanonicalEvolution_zero_ae_eq_initialSeries
      originalFlow.regularity originalFlow.dimension_at_least_two
      parameters.epsilon_positive initial.oneParticleDensity s
  filter_upwards [hseries] with z hz
  rw [equation570CanonicalCorrelationTarget_paperParticleLabelSet,
    hflow.correlation_symm_apply,
    ENNReal.ofReal_toReal (hflow.rescaledCorrelation_ne_top s 0 z), hz]

/-- Exact missing sector-permutation API for carrier-independent relabeling
of the canonical target.  An equivalence between `Fin first` and `Fin second`
forces equal cardinalities; the cross-`Fin` statement exposes that fact
without a hidden cast. -/
def Equation570ZeroBasedCorrelationEquivariant
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ {first second : ℕ} (e : Fin first ≃ Fin second)
    (z : Boltzmann.Configuration d second),
    data.correlation first 0
        ((paperConfigurationMeasurableEquiv d first).symm
          (fun i => z (e i))) =
      data.correlation second 0
        ((paperConfigurationMeasurableEquiv d second).symm z)

/-- Under the exact sector-permutation premise, the canonical target is
natural under every equivalence of finite label carriers. -/
theorem equation570CanonicalCorrelationTarget_relabel
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinvariant : Equation570ZeroBasedCorrelationEquivariant data)
    {Q R : Finset ℕ} (e : Q ≃ R)
    (z : LabelConfiguration d R) :
    equation570CanonicalCorrelationTarget data Q
        (fun label => z (e label)) =
      equation570CanonicalCorrelationTarget data R z := by
  let canonicalEquiv : Fin Q.card ≃ Fin R.card :=
    (Q.orderIsoOfFin rfl).toEquiv |>.trans e |>.trans
      (R.orderIsoOfFin rfl).toEquiv.symm
  have h := hinvariant canonicalEquiv
    (equation570CanonicalTargetFinConfiguration R z)
  change equation570CanonicalTargetZeroBasedCorrelation data Q.card
      (fun i => z (e (Q.orderIsoOfFin rfl i))) =
    equation570CanonicalTargetZeroBasedCorrelation data R.card
      (equation570CanonicalTargetFinConfiguration R z)
  simpa [Equation570ZeroBasedCorrelationEquivariant,
    equation570CanonicalTargetZeroBasedCorrelation, canonicalEquiv,
    equation570CanonicalTargetFinConfiguration] using h

end

end Boltzmann.Main
