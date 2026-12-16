module

public import Boltzmann.HardSphere.InteractionIndicators

/-!
# Lemma 5.9 for C-molecules: the truncated indicator is at most `1_M`

Locked source: arXiv:2408.07818v3, Lemma 5.9 and equation (5.16), printed
page 42; Definition 5.3(1) with Footnote 7, printed page 40; equation (3.8),
printed page 29.

Lemma 5.9 states `1^{Lambda,Gamma}_M <= 1_M` for every molecule `M`.  For a
C-molecule the paper's whole proof is one sentence: `1_M` only requires that
all collisions in `M` happen as expected, while `1^{Lambda,Gamma}_M`
additionally prohibits pre-collisional configurations that `M` does not
contain.

In Lean that difference is literally one field.  A
`Definition53MoleculeReductionWitness` carries the topological reduction, the
particle-line match, and Footnote 7's `noUnexpectedPrecollisions`.  Dropping
the third field gives the equation-(3.8) event on the same ambient carrier
and the same partial trajectory, and the indicator inequality follows.

Scope.  This is the C-molecule half of Lemma 5.9 only.  The O-atom half,
equation (5.16), needs the equation-(5.10) factorization together with the
joined-pair overlap factors and the order factor `1_prec`; it is not proved
here.  Nothing here constructs a Definition-5.3 realization, and the
equation-(3.8) event below is stated on the Definition-5.3 ambient carrier,
not identified with `moleculeReductionIndicator` on the molecule's own
configuration carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- The equation-(3.8) witness on the Definition-5.3 ambient carrier: the
molecule's own partial trajectory topologically reduces to `M`, with the
particle lines matched.

This is exactly `Definition53MoleculeReductionWitness` without Footnote 7's
`noUnexpectedPrecollisions`, which is the difference Lemma 5.9 exploits. -/
structure Definition38MoleculeReductionWitness
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) where
  reduction : AssociatedTopologicalReduction M.data epsilon
    (definition53MoleculePartialTrajectory truncated M z0) tau
  particleLines : Definition53ReductionMatchesParticleLines M reduction

/-- The proposition indicated by `1_M(z0)` on the Definition-5.3 carrier. -/
def Definition38MoleculeEvent
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Nonempty (Definition38MoleculeReductionWitness truncated M z0)

/-- Equation (3.8)'s real-valued indicator on the Definition-5.3 carrier. -/
noncomputable def definition38MoleculeIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) : ℝ := by
  classical
  exact if Definition38MoleculeEvent truncated M z0 then 1 else 0

@[simp]
theorem definition38MoleculeIndicator_eq_one_iff
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition38MoleculeIndicator truncated M z0 = 1 ↔
      Definition38MoleculeEvent truncated M z0 := by
  classical
  simp [definition38MoleculeIndicator]

@[simp]
theorem definition38MoleculeIndicator_eq_zero_iff
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition38MoleculeIndicator truncated M z0 = 0 ↔
      ¬ Definition38MoleculeEvent truncated M z0 := by
  classical
  simp [definition38MoleculeIndicator]

theorem definition38MoleculeIndicator_nonneg
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    0 ≤ definition38MoleculeIndicator truncated M z0 := by
  classical
  unfold definition38MoleculeIndicator
  split_ifs <;> norm_num

/-- Forget Footnote 7's clause from a Definition-5.3 witness. -/
def Definition53MoleculeReductionWitness.toDefinition38
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (witness : Definition53MoleculeReductionWitness truncated M z0) :
    Definition38MoleculeReductionWitness truncated M z0 where
  reduction := witness.reduction
  particleLines := witness.particleLines

/-- The truncated event implies the equation-(3.8) event. -/
theorem definition38MoleculeEvent_of_definition53TruncatedMoleculeEvent
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (hevent : Definition53TruncatedMoleculeEvent truncated M z0) :
    Definition38MoleculeEvent truncated M z0 :=
  hevent.elim fun witness => ⟨witness.toDefinition38⟩

/-- **Lemma 5.9 for C-molecules.**  The Definition-5.3 truncated indicator is
pointwise at most the equation-(3.8) molecule indicator. -/
theorem lemma59_definition53TruncatedMoleculeIndicator_le
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53TruncatedMoleculeIndicator truncated M z0 ≤
      definition38MoleculeIndicator truncated M z0 := by
  classical
  by_cases hevent : Definition53TruncatedMoleculeEvent truncated M z0
  · rw [(definition53TruncatedMoleculeIndicator_eq_one_iff truncated M z0).2 hevent,
      (definition38MoleculeIndicator_eq_one_iff truncated M z0).2
        (definition38MoleculeEvent_of_definition53TruncatedMoleculeEvent hevent)]
  · rw [(definition53TruncatedMoleculeIndicator_eq_zero_iff truncated M z0).2 hevent]
    exact definition38MoleculeIndicator_nonneg truncated M z0

end

end Boltzmann.HardSphere
