module

public import Boltzmann.Main.Proposition518Equation579PenroseFiberCumulantRepresentationBoundary

/-!
# Equation-(5.70) triangular construction boundary for Penrose cumulants

## Source map

Proposition 5.18 on printed page 54 states the initial cumulant expansion
(5.70).  Its proof specializes the initial law to `Q0 = [s]`, rewrites the
grand-canonical series as (5.74)--(5.75), applies inclusion-exclusion in
(5.76), and applies the Penrose forest decomposition in (5.77) on printed
page 55.  Regrouping by `H1 union p(L2) = H0` then gives (5.78)--(5.79).

This module isolates the finite triangular algebra in that argument.  An
`Equation570CumulantFamily` is indexed by every finite label carrier.  The
complete `equation570Expansion` sums its coefficient over every subset of an
arbitrary finite carrier `Q`, with the one-particle tensor on the complement.
Equality of two such expansions for every admissible `Q` with
`Q.card <= A 0` determines their coefficients throughout that range: the
coefficient of the top subset has tensor factor one, and strong induction
removes all proper subsets, whose cardinalities remain admissible.  Requiring
every admissible finite `Q`, rather than only one complete `[s]` aggregate, is
essential for this triangular uniqueness step and matches the range in
printed equation (5.70).

The source record supplies a local raw family, the exact admissible-`Q`
expansion identity, and a pointwise lift of each nonempty local coefficient in
the paper range `1 <= s <= A 0` to the committed ambient raw Penrose-fiber
graph sum.  The terminal theorem combines triangular uniqueness with that
lift to obtain the existing nonempty Penrose-fiber representation predicate.
The final target is almost everywhere only because that predicate uses the
volume-measure interface; the supplied construction equalities themselves
are pointwise.

## Scope and nonclaims

This is a conditional construction boundary.  It does not derive the record
from the equation-(1.7) initial law, construct the local raw family, or prove
that the ambient raw graph expression depends only on `z_H0`.  In particular,
the cross indicator retained in the equation-(5.79) implementation may still
read coordinates outside `H0`; no silent locality or carrier identification
is introduced here.

The committed graph carrier remains the unordered non-diagonal Penrose
implementation and its literal selected range.  No declaration identifies
that range with all paper forests, constructs the paper's `L1` or `L1 union
L2`, or proves a no-isolated-vertices statement.  The nonempty lift deliberately
does not supply the separate empty-target normalization.  The module proves
neither an unconditional full equation (5.79), the estimates (5.81)--(5.82),
Proposition 5.18 from its hypotheses, a rate, nor Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- A real coefficient family indexed by every finite particle-label
carrier, in the shape of the coefficients in equation (5.70). -/
abbrev Equation570CumulantFamily (d : ℕ) :=
  (H : Finset ℕ) → LabelConfiguration d H → ℝ

/-- A subset of an arbitrary finite equation-(5.70) carrier `Q`. -/
abbrev Equation570Subset (Q : Finset ℕ) :=
  {H : Finset ℕ // H ∈ Q.powerset}

/-- Restrict an arbitrary finite-carrier configuration to one subset in the
equation-(5.70) expansion. -/
def equation570Restrict
    {d : ℕ} {Q : Finset ℕ} (H : Equation570Subset Q)
    (z : LabelConfiguration d Q) : LabelConfiguration d H.1 :=
  fun label => z ⟨label.1, Finset.mem_powerset.mp H.2 label.2⟩

/-- The one-particle tensor over the complement `Q \ H` in equation (5.70). -/
def equation570TensorComplement
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    {Q : Finset ℕ} (H : Equation570Subset Q)
    (z : LabelConfiguration d Q) : ℝ :=
  ∏ label : {label : ℕ // label ∈ Q},
    if label.1 ∈ H.1 then 1 else f (z label)

/-- The complete triangular subset expansion in equation (5.70), on an
arbitrary finite carrier. -/
noncomputable def equation570Expansion
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (family : Equation570CumulantFamily d)
    (Q : Finset ℕ) (z : LabelConfiguration d Q) : ℝ :=
  ∑ H : Equation570Subset Q,
    equation570TensorComplement f H z *
      family H.1 (equation570Restrict H z)

private theorem equation570Expansion_unique
    {d : ℕ} {parameters : Proposition325Parameters}
    (f : Boltzmann.PhasePoint d → ℝ)
    (first second : Equation570CumulantFamily d)
    (hexpansion : ∀ (Q : Finset ℕ) (z : LabelConfiguration d Q),
      Q.card ≤ parameters.A 0 →
      equation570Expansion f first Q z =
        equation570Expansion f second Q z) :
    ∀ (Q : Finset ℕ), Q.card ≤ parameters.A 0 →
      ∀ (z : LabelConfiguration d Q),
      first Q z = second Q z := by
  intro Q
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
      intro hQ z
      let top : Equation570Subset Q :=
        ⟨Q, Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩
      have htop_mem : top ∈
          (Finset.univ : Finset (Equation570Subset Q)) :=
        Finset.mem_univ top
      have hrest :
          (∑ H ∈ (Finset.univ : Finset (Equation570Subset Q)).erase top,
              equation570TensorComplement f H z *
                first H.1 (equation570Restrict H z)) =
            ∑ H ∈ (Finset.univ : Finset (Equation570Subset Q)).erase top,
              equation570TensorComplement f H z *
                second H.1 (equation570Restrict H z) := by
        apply Finset.sum_congr rfl
        intro H hH
        have hne : H ≠ top := (Finset.mem_erase.mp hH).1
        have hsubset : H.1 ⊆ Q := Finset.mem_powerset.mp H.2
        have hproper : H.1 ⊂ Q := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
          intro hEq
          apply hne
          apply Subtype.ext
          exact hEq
        have hHcard : H.1.card ≤ parameters.A 0 :=
          (Finset.card_le_card hsubset).trans hQ
        rw [ih H.1 hproper hHcard (equation570Restrict H z)]
      have hEq := hexpansion Q z hQ
      unfold equation570Expansion at hEq
      rw [← Finset.add_sum_erase
          (Finset.univ : Finset (Equation570Subset Q))
          (fun H => equation570TensorComplement f H z *
            first H.1 (equation570Restrict H z)) htop_mem,
        ← Finset.add_sum_erase
          (Finset.univ : Finset (Equation570Subset Q))
          (fun H => equation570TensorComplement f H z *
            second H.1 (equation570Restrict H z)) htop_mem] at hEq
      rw [hrest] at hEq
      have htopTensor : equation570TensorComplement f top z = 1 := by
        unfold equation570TensorComplement
        apply Finset.prod_eq_one
        intro label _hlabel
        simp [top]
      have htopRestrict : equation570Restrict top z = z := by
        funext label
        rfl
      rw [htopTensor, one_mul, htopRestrict] at hEq
      have hTop : first top.1 z = second top.1 z :=
        add_right_cancel (by simpa only [one_mul] using hEq)
      simpa [top] using hTop

/-- Source-facing equation-(5.70) construction data sufficient to recover the
nonempty raw Penrose-fiber cumulants.  The expansion identity is required on
every finite carrier of cardinality at most `A 0`; the ambient lift is required
only for nonempty paper targets in `1 <= s <= A 0`, so no empty normalization
is hidden in the record. -/
structure Proposition518Equation570PenroseCumulantConstruction
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) where
  rawLocal : Equation570CumulantFamily d
  rawLocal_lift : ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
      ∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
      ∀ (z : PaperConfiguration d s),
    rawLocal H0.1 (restrictPaperConfiguration H0 z) =
      equation579H0FilteredPenroseFiberGraphSum data H0 z
  equation570 : ∀ (Q : Finset ℕ) (z : LabelConfiguration d Q),
    Q.card ≤ parameters.A 0 →
    equation570Expansion (data.fA 0)
        (fun H zH => data.cumulant H 0 zH) Q z =
      equation570Expansion (data.fA 0) rawLocal Q z

/-- The admissible-carrier equation-(5.70) construction determines each
nonempty initial cumulant and therefore inhabits the committed raw
Penrose-fiber representation boundary. -/
theorem
    proposition518Equation579NonemptyPenroseFiberCumulantRepresentation_of_equation570
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (source : Proposition518Equation570PenroseCumulantConstruction data) :
    Proposition518Equation579NonemptyPenroseFiberCumulantRepresentation data := by
  intro s hs1 hsA H0 hH0
  have hHcard : H0.1.card ≤ parameters.A 0 := by
    calc
      H0.1.card ≤ (paperParticleLabelSet s).card :=
        Finset.card_le_card (Finset.mem_powerset.mp H0.2)
      _ = s := by simp [paperParticleLabelSet]
      _ ≤ parameters.A 0 := hsA
  filter_upwards [] with z
  calc
    data.cumulant H0.1 0 (restrictPaperConfiguration H0 z) =
        source.rawLocal H0.1 (restrictPaperConfiguration H0 z) :=
      equation570Expansion_unique (data.fA 0)
        (fun H zH => data.cumulant H 0 zH) source.rawLocal
        source.equation570 H0.1 hHcard
          (restrictPaperConfiguration H0 z)
    _ = equation579H0FilteredPenroseFiberGraphSum data H0 z :=
      source.rawLocal_lift s hs1 hsA H0 hH0 z

end

end Boltzmann.Main
