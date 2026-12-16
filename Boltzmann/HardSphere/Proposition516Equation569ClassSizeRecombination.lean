module

public import Boltzmann.HardSphere.Proposition516Equation568ActualInfiniteFactorization
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers
public import Boltzmann.HardSphere.Remark513Definition511Average

/-!
# Class-size recombination in equation (5.69)

Equation (5.69) removes the fixed non-root-size grading from the single-root
and retained Definition-5.11 class sums.  This file supplies the corresponding
generic sigma-fiber reindexing.  The retained theorem accepts an arbitrary
eligibility predicate, through which a later caller can preserve the paper's
previous-root containment and root-descent clauses.  Those concrete clauses
and their descent to the quotient are not constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators Topology

noncomputable section

/-- Removing the fixed non-root particle count from a single-root
Definition-5.11 class sum is an exact reindexing. -/
theorem proposition516Equation569_definition511T_sizeFiber_tsum
    (parameters : Definition57Parameters) (ell : ℕ)
    (term : Definition511T parameters ell → ℝ) :
    (∑' indexed : Σ nonrootCount : ℕ,
        {definition511Class : Definition511T parameters ell //
          definition537Definition511FParticleCount definition511Class - 1 =
            nonrootCount},
      term indexed.2.1) =
      ∑' definition511Class, term definition511Class := by
  exact proposition516Equation568_tsum_totalFiber_reindex
    (fun definition511Class : Definition511T parameters ell ↦
      definition537Definition511FParticleCount definition511Class - 1)
    term

/-- Canonical-one-root specialization to the descended physical class
average.  This uses `Definition511T`, whose normalized root is fixed.  The
additional equivalence from a class rooted at an arbitrary singleton `{r}`
to this canonical carrier remains a separate label-normalization bridge. -/
theorem proposition516Equation569_singleRootClassAverage_sizeFiber_tsum
    (parameters : Definition57Parameters) (ell : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    (∑' indexed : Σ nonrootCount : ℕ,
        {definition511Class : Definition511T parameters ell //
          definition537Definition511FParticleCount definition511Class - 1 =
            nonrootCount},
      definition511FRemark513Average parameters ell 1 rawTerm rawInvariant
        indexed.2.1) =
      ∑' definition511Class : Definition511T parameters ell,
        definition511FRemark513Average parameters ell 1 rawTerm rawInvariant
          definition511Class := by
  exact proposition516Equation569_definition511T_sizeFiber_tsum parameters ell
    (definition511FRemark513Average parameters ell 1 rawTerm rawInvariant)

/-- Removing the fixed non-root count from an eligible retained-class sum is
an exact reindexing.  The subtype keeps every eligibility clause on the same
class carrier on both sides. -/
theorem proposition516Equation569_definition511F_eligible_sizeFiber_tsum
    (parameters : Definition57Parameters) (ell s : ℕ)
    (eligible : Definition511F parameters ell s → Prop)
    (term : {definition511Class : Definition511F parameters ell s //
      eligible definition511Class} → ℝ) :
    (∑' indexed : Σ nonrootCount : ℕ,
        {definition511Class :
            {definition511Class : Definition511F parameters ell s //
              eligible definition511Class} //
          definition537Definition511FParticleCount definition511Class.1 - s =
            nonrootCount},
      term indexed.2.1) =
      ∑' definition511Class, term definition511Class := by
  exact proposition516Equation568_tsum_totalFiber_reindex
    (fun definition511Class :
        {definition511Class : Definition511F parameters ell s //
          eligible definition511Class} ↦
      definition537Definition511FParticleCount definition511Class.1 - s)
    term

/-- Retained-class-average template for the second equality in (5.69).  An
eligibility predicate is an explicit parameter; defining the paper-specific
containment/descent predicate, proving it invariant, and instantiating it are
separate carrier bridges, not assumptions hidden in this reindexing. -/
theorem proposition516Equation569_retainedClassAverage_eligible_sizeFiber_tsum
    (parameters : Definition57Parameters) (ell s : ℕ)
    (eligible : Definition511F parameters ell s → Prop)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    (∑' indexed : Σ nonrootCount : ℕ,
        {definition511Class :
            {definition511Class : Definition511F parameters ell s //
              eligible definition511Class} //
          definition537Definition511FParticleCount definition511Class.1 - s =
            nonrootCount},
      definition511FRemark513Average parameters ell s rawTerm rawInvariant
        indexed.2.1.1) =
      ∑' definition511Class :
          {definition511Class : Definition511F parameters ell s //
            eligible definition511Class},
        definition511FRemark513Average parameters ell s rawTerm rawInvariant
          definition511Class.1 := by
  exact proposition516Equation569_definition511F_eligible_sizeFiber_tsum
    parameters ell s eligible
    (fun definition511Class ↦
      definition511FRemark513Average parameters ell s rawTerm rawInvariant
        definition511Class.1)

end

end Boltzmann.HardSphere
