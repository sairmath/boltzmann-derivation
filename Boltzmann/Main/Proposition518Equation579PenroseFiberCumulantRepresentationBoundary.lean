module

public import Boltzmann.Estimates.Proposition518Equation579H0FilteredRealCoefficientSeries
public import Boltzmann.Main.Proposition518Equation579ConcreteSignedH0CumulantBoundary

/-!
# Raw Penrose-fiber boundary for the equation-(5.79) cumulant representation

## Source map and exact algebra

On printed page 55, equation (5.76) expands the complement interaction graph
by inclusion-exclusion, and equation (5.77) groups those graphs through a
Penrose map and its fibers.  Equation (5.79) then displays the signed forest
expression regrouped by the carrier `H0 = H1 union p(L2)`.  This module
records the source-facing expression immediately before the already-proved
finite Penrose-fiber factorization: it sums the raw graph weights inside each
certified fiber while retaining the literal `H1`, certified output, canonical
`H0` filter, ambient-series coefficient, sign, close event, and full ambient
configuration.

The first theorem applies `sum_penroseFiber_factorization` separately inside
every retained branch.  It proves pointwise that this raw fiber sum is the
existing canonical-`H0` signed fixed-multiplier sum.  This is finite algebra;
it assumes no cumulant identity, performs no integral or infinite-sum
interchange, and infers no individual equality from an aggregate equality.

## Representation boundary

The global predicate states the still-missing numerical source identity: for
every admissible sector and every target `H0`, the actual restricted initial
cumulant is almost everywhere the raw fiber graph sum.  The equivalence
theorem shows that this source identity is exactly sufficient for the
historical canonical
`Proposition518Equation579ConcreteSignedCumulantRepresentation` with tensor
carrier `H0` and the actual ambient-series coefficient.  The forward and
reverse directions use only the pointwise finite factorization.

The source data already formalized elsewhere do not construct this numerical
identity.  Equation (3.15) constrains only the complete finite `H0` aggregate;
its terms cannot be recovered individually from that aggregate.  The
zero-layer part of equation (3.18) only removes the aggregate error, equation
(3.16) only identifies `f^A(0)` with the initial density, and the exact-Clause-C
records contain geometric representatives, bridges, remainder-label data,
and the Clause-C forest property but no cumulant equality.  Consequently none
of those interfaces inhabits the predicate defined here.

The nonempty and empty predicates expose one further logical distinction.
The selected-forest zero-time consumers request representations only for
nonempty `H0`.  The historical global predicate additionally requests the
empty-target identity.  That second obligation is a separate normalization
statement; this module decomposes the global predicate exactly and does not
claim that the empty normalization follows from `E_empty = 1`, partition
cancellation, or the existing Penrose implementation.

## Implementation and nonclaims

The edge carrier is the committed unordered, non-diagonal implementation,
and the output range is the literal range of its rooted Penrose selection.
No declaration identifies that range with a type of all paper forests,
constructs a paper `L1` or `L1 union L2`, or proves a no-isolated-vertices
forest representation.  The tensor carrier is fixed visibly to `H0`; this is
the same conservative implementation specialization used by the canonical
consumer, not an assertion that printed equation (5.79) identifies its
unsubscripted `H` with `H0`.

This boundary is corrected and conservative toward the estimates on printed
page 56.  It proves neither printed (5.81) nor (5.82), the initial cumulant
representation itself, Proposition 5.18, a `B0` consequence, a zero-time
rate, or Theorem 1.  In particular, it introduces no hidden empty-target
normalization and makes no all-forest identification.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The raw equation-(5.76)--(5.77) graph sum inside each certified Penrose
fiber, with the canonical `H0` filter and full ambient coefficient retained. -/
noncomputable def equation579H0FilteredPenroseFiberGraphSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (z : PaperConfiguration d s) : ℝ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        equation579AmbientSeriesRealCoefficient data H0 H1 z *
          ((-1 : ℝ) ^ H1.1.card *
            ∑ G ∈ penroseFiber
                (equation579UnorderedPenrosePossibleEdges H1)
                ((equation579UnorderedPenroseSpecification H1).selected F.1)
                ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
              (-1 : ℝ) ^ G.card *
                ∏ edge ∈ G,
                  penroseEventIndicator
                    (equation579UnorderedPenroseCloseEvent
                      z parameters.epsilon edge))
      else 0

/-- The established finite Penrose-fiber factorization turns the raw graph
sum pointwise into the canonical signed ambient-series sum. -/
theorem equation579H0FilteredPenroseFiberGraphSum_eq_ambientSeriesSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    equation579H0FilteredPenroseFiberGraphSum data H0 z =
      equation579H0FilteredAmbientSeriesSum data H0 H0 z := by
  classical
  unfold equation579H0FilteredPenroseFiberGraphSum
    equation579H0FilteredAmbientSeriesSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
  apply Finset.sum_congr rfl
  intro H1 _
  apply Finset.sum_congr rfl
  intro F _
  by_cases hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hretained, ite_true]
    rw [sum_penroseFiber_factorization
      (equation579UnorderedPenrosePossibleEdges H1)
      ((equation579UnorderedPenroseSpecification H1).selected F.1)
      ((equation579UnorderedPenroseSpecification H1).forbidden F.1)
      ((equation579UnorderedPenroseSpecification H1).selected_subset F.1 F.2)
      ((equation579UnorderedPenroseSpecification H1)
        |>.selected_disjoint_forbidden F.1 F.2)
      (fun edge ↦ penroseEventIndicator
        (equation579UnorderedPenroseCloseEvent z parameters.epsilon edge))]
    unfold equation579FixedPenroseMultiplier
    ring
  · simp [hretained]

/-- The missing all-target numerical source identity before finite
Penrose-fiber factorization. -/
def Proposition518Equation579PenroseFiberCumulantRepresentation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    ∀ H0 : PaperLabelSubset s,
      (fun z : PaperConfiguration d s ↦
        data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)) =ᵐ[volume]
        equation579H0FilteredPenroseFiberGraphSum data H0

/-- The raw all-target source identity is equivalent to the historical
canonical concrete-signed representation with the actual ambient coefficient. -/
theorem proposition518Equation579PenroseFiberCumulantRepresentation_iff_concreteSigned
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Proposition518Equation579PenroseFiberCumulantRepresentation data ↔
      Proposition518Equation579ConcreteSignedCumulantRepresentation data
        (fun _s H0 H1 _F z ↦
          equation579AmbientSeriesRealCoefficient data H0 H1 z) := by
  constructor
  · intro hsource s hs1 hsA H0
    filter_upwards [hsource s hs1 hsA H0] with z hz
    exact hz.trans
      (equation579H0FilteredPenroseFiberGraphSum_eq_ambientSeriesSum
        data H0 z)
  · intro hcanonical s hs1 hsA H0
    filter_upwards [hcanonical s hs1 hsA H0] with z hz
    exact hz.trans
      (equation579H0FilteredPenroseFiberGraphSum_eq_ambientSeriesSum
        data H0 z).symm

/-- The missing source identity restricted to the nonempty targets consumed
by the selected-forest zero-time estimates. -/
def Proposition518Equation579NonemptyPenroseFiberCumulantRepresentation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    ∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
      (fun z : PaperConfiguration d s ↦
        data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)) =ᵐ[volume]
        equation579H0FilteredPenroseFiberGraphSum data H0

/-- The additional empty-target normalization demanded only by the
historical all-target representation predicate. -/
def Proposition518Equation579EmptyPenroseFiberCumulantNormalization
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    ∀ H0 : PaperLabelSubset s, H0.1 = ∅ →
      (fun z : PaperConfiguration d s ↦
        data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)) =ᵐ[volume]
        equation579H0FilteredPenroseFiberGraphSum data H0

/-- The all-target raw representation is exactly the conjunction of its
nonempty source identity and its separate empty-target normalization. -/
theorem proposition518Equation579PenroseFiberCumulantRepresentation_iff_nonempty_and_empty
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Proposition518Equation579PenroseFiberCumulantRepresentation data ↔
      Proposition518Equation579NonemptyPenroseFiberCumulantRepresentation data ∧
        Proposition518Equation579EmptyPenroseFiberCumulantNormalization data := by
  constructor
  · intro h
    exact ⟨
      fun s hs1 hsA H0 _hH0 ↦ h s hs1 hsA H0,
      fun s hs1 hsA H0 _hH0 ↦ h s hs1 hsA H0⟩
  · rintro ⟨hnonempty, hempty⟩ s hs1 hsA H0
    by_cases hH0 : H0.1.Nonempty
    · exact hnonempty s hs1 hsA H0 hH0
    · exact hempty s hs1 hsA H0
        (Finset.not_nonempty_iff_eq_empty.mp hH0)

end

end Boltzmann.Main
