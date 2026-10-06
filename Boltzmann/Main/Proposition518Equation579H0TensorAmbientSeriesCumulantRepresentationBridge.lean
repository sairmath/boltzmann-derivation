module

public import Boltzmann.Main.Proposition518Equation579ConcreteSignedH0CumulantBoundary
public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMagnitudeConsumer

/-!
# Canonical-`H0` concrete-signed cumulant representation bridge

## Source map and carrier choice

Equation (5.79) on printed page 55 writes the retained tensor with an
unsubscripted carrier `H`, while equation (5.82) on printed page 56 displays
the carrier `H0`.  This module makes the implementation specialization
`H = H0` explicit in the canonical coefficient
`equation579AmbientSeriesRealCoefficient data H0 H1 z`.  It does not claim
that the paper identifies those carriers in equation (5.79).

The first theorem is a genuinely one-target equivalence.  It unfolds the
nonempty `RepresentationAt` predicate into `H0.1.Nonempty` together with the
actual restricted-cumulant identity for the concrete canonical-`H0` Penrose
sum.  The coefficient retains every `H1`, certified-output, and ambient-
configuration dependency; the certified output is ignored only because the
ambient-series coefficient itself is independent of that output.  The same
single `parameters.epsilon` occurs in the concrete multiplier.

## Stronger existing predicate boundary

`Proposition518Equation579ConcreteSignedCumulantRepresentation` is
structurally stronger than the one-target identity: it quantifies over every
admissible particle sector and every target, including the empty target.  The
second theorem projects that supplied stronger predicate to one requested
nonempty target, and the third packages those projections for every nonempty
target in one fixed upper-capped sector.  The lower bound `1 <= s` required by
the source predicate is derived from target nonemptiness rather than exposed
as a redundant argument.  Neither theorem needs an empty representation in
its conclusion, but the source predicate still contains that obligation by
definition.  Callers possessing only one target identity can use the first
equivalence directly without supplying any global or empty-target premise.

## Nonclaims

No declaration constructs or proves inhabitance of either representation
premise.  The module consumes only an explicitly supplied termwise identity;
it does not infer a termwise fact from equation (3.15), an aggregate equality,
or an integral.  It does not identify the certified output range with all
paper forests, construct `L1` or `L1 union L2`, prove factorization through
the restricted configuration, validate equation (5.81), or prove complete
equation (5.82), Proposition 5.18, a zero-time rate, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The nonempty one-target representation is exactly the corresponding
canonical concrete-signed identity with tensor carrier `H0`. -/
theorem
    proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt_iff_concreteSignedAt
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (H0 : PaperLabelSubset s) :
    Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
        data H0 ↔
      H0.1.Nonempty ∧
        (fun z : PaperConfiguration d s ↦
          data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)) =ᵐ[volume]
          equation579UnorderedPenroseH0FilteredFixedMultiplierSum
            H0 parameters.epsilon
              (fun H1 _F z ↦
                equation579AmbientSeriesRealCoefficient data H0 H1 z) := by
  rfl

/-- The existing globally quantified concrete-signed representation, with
the canonical target-dependent coefficient, projects to one requested
nonempty target in an admissible sector. -/
theorem
    proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt_of_concreteSigned
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hrepresentation :
      Proposition518Equation579ConcreteSignedCumulantRepresentation data
        (fun _s H0 H1 _F z ↦
          equation579AmbientSeriesRealCoefficient data H0 H1 z))
    (hsA : s ≤ parameters.A 0)
    (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty) :
    Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
      data H0 := by
  have hs1 : 1 ≤ s := by
    obtain ⟨label, hlabel⟩ := hH0
    have hlabelPaper : label ∈ paperParticleLabelSet s :=
      (Finset.mem_powerset.mp H0.2) hlabel
    rw [paperParticleLabelSet] at hlabelPaper
    exact (Finset.mem_Icc.mp hlabelPaper).1.trans
      (Finset.mem_Icc.mp hlabelPaper).2
  exact
    (proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt_iff_concreteSignedAt
      H0).2 ⟨hH0, hrepresentation s hs1 hsA H0⟩

/-- In one fixed admissible sector, the same supplied global representation
projects to the family required only on nonempty targets. -/
theorem
    all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_concreteSigned
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hrepresentation :
      Proposition518Equation579ConcreteSignedCumulantRepresentation data
        (fun _s H0 H1 _F z ↦
          equation579AmbientSeriesRealCoefficient data H0 H1 z))
    (hsA : s ≤ parameters.A 0) :
    ∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
      Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
        data H0 := by
  intro H0 hH0
  exact
    proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt_of_concreteSigned
      hrepresentation hsA H0 hH0

#print axioms
  proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt_iff_concreteSignedAt
#print axioms
  proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt_of_concreteSigned
#print axioms
  all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_concreteSigned

end

end Boltzmann.Main
