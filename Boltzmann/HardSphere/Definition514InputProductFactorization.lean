module

public import Boltzmann.HardSphere.Definition514SingleComponentExactT

/-!
# Actual input-product factorization for Definition 5.14

The line-carrier decomposition from C461 is upgraded to a product identity
that preserves every literal physical label.  Since a discarded single
component contains no line labeled in the previous set, a product over
`p(M) \ Hprev` splits into the residual factor and unrestricted factors on
all discarded single components.  A final theorem rewrites those factors on
the normalized exact `T` representatives from C472 and explicitly applies
the inverse label swap inside the one-particle factor.

This is the algebraic input-tensor part of (5.60).  It does not assert the
Penrose-operator factorization (5.59), an integral factorization, (5.58),
(5.61), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical
open scoped BigOperators

noncomputable section

/-- Every physical label in a discarded single component lies outside the
previous label set, exactly as required by the residual/single-component
decomposition in the proof of Proposition 5.16. -/
theorem definition514SingleComponent_label_not_mem_previous
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev)
    (line : (definition514SingleComponent M Hprev root).data.incidence.Line) :
    (definition514SingleComponent M Hprev root).labels line ∉ Hprev := by
  let component := definition57ExactComponentOfLine M.1 root.1
  let components : Finset M.1.data.incidence.MoleculeComponent := {component}
  let single := canonicalComponentRestrictionLabeledMolecule M.1 components
  let realization := canonicalComponentRestrictionRealization
    M.1.wellFormed components
  have hno :=
    ((definition514CanonicalResidual_discarded_iff_single M Hprev component).mp
      root.2.2).1
  change single.labels line ∉ Hprev
  obtain ⟨sourceLine, rfl⟩ := realization.lineEquiv.surjective line
  have howner :
      definition57ExactComponentOfLine M.1 sourceLine.1 = component := by
    apply Finset.mem_singleton.mp
    exact (M.1.data.mem_linesInMoleculeComponents_iff
      M.1.wellFormed.lineEndWellFormed components sourceLine.1).mp sourceLine.2
  have hnaming : single.labels (realization.lineEquiv sourceLine) =
      M.1.labels sourceLine.1 := by
    exact componentRestrictionLabeling_naming M.1 components sourceLine
  rw [hnaming]
  exact hno sourceLine.1 howner

/-- Any commutative product of literal line-label factors splits over the
actual canonical residual and all actual discarded single components. -/
theorem definition514_lineLabel_prod_eq_residual_mul_single
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {A : Type*} [CommMonoid A] (factor : ℕ → A) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    let single := fun root : Definition514SingleRoot M Hprev =>
      definition514SingleComponent M Hprev root
    (∏ line : M.1.data.incidence.Line, factor (M.1.labels line)) =
      (∏ line : R.data.incidence.Line, factor (R.labels line)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (single root).data.incidence.Line,
            factor ((single root).labels line) := by
  let R := canonicalComponentRestrictionLabeledMolecule M.1
    (definition514CanonicalResidualComponents M.1 Hprev)
  let single := fun root : Definition514SingleRoot M Hprev =>
    definition514SingleComponent M Hprev root
  let e := definition514LineEquivResidualAndSingleComponents M Hprev
  change (∏ line : M.1.data.incidence.Line, factor (M.1.labels line)) =
    (∏ line : R.data.incidence.Line, factor (R.labels line)) *
      ∏ root : Definition514SingleRoot M Hprev,
        ∏ line : (single root).data.incidence.Line,
          factor ((single root).labels line)
  have h := e.symm.prod_comp (fun line => factor (M.1.labels line))
  rw [Fintype.prod_sum_type, Fintype.prod_sigma] at h
  calc
    _ = (∏ line : R.data.incidence.Line,
          factor (M.1.labels (e.symm (Sum.inl line)))) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (single root).data.incidence.Line,
            factor (M.1.labels (e.symm (Sum.inr ⟨root, line⟩))) := h.symm
    _ = _ := by
      congr 1

/-- The product restricted to labels outside `Hprev` splits into the same
restricted residual product and unrestricted single-component products.
No membership fact is inferred from an aggregate equality: each single
factor is discharged by the pointwise theorem above. -/
theorem definition514_lineLabel_prod_outsidePrevious_eq
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {A : Type*} [CommMonoid A] (factor : ℕ → A) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    let single := fun root : Definition514SingleRoot M Hprev =>
      definition514SingleComponent M Hprev root
    (∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1 else factor (M.1.labels line)) =
      (∏ line : R.data.incidence.Line,
        if R.labels line ∈ Hprev then 1 else factor (R.labels line)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (single root).data.incidence.Line,
            factor ((single root).labels line) := by
  calc
    _ = (∏ line : (canonicalComponentRestrictionLabeledMolecule M.1
          (definition514CanonicalResidualComponents M.1 Hprev)).data.incidence.Line,
          if (canonicalComponentRestrictionLabeledMolecule M.1
            (definition514CanonicalResidualComponents M.1 Hprev)).labels line ∈ Hprev
          then 1 else factor ((canonicalComponentRestrictionLabeledMolecule M.1
            (definition514CanonicalResidualComponents M.1 Hprev)).labels line)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (definition514SingleComponent M Hprev root).data.incidence.Line,
            (if (definition514SingleComponent M Hprev root).labels line ∈ Hprev
              then 1 else factor
                ((definition514SingleComponent M Hprev root).labels line)) :=
      definition514_lineLabel_prod_eq_residual_mul_single M Hprev
        (fun label => if label ∈ Hprev then 1 else factor label)
    _ = _ := by
      congr 1
      apply Fintype.prod_congr
      intro root
      apply Fintype.prod_congr
      intro line
      rw [ite_eq_right]
      exact definition514SingleComponent_label_not_mem_previous
        M Hprev root line

/-- Rewriting one discarded factor on its normalized exact `T` carrier
requires the explicit inverse ambient swap.  This is the representation
bridge that prevents silently treating inherited and normalized labels as
identical. -/
theorem definition514SingleComponent_labelProduct_eq_normalized
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev)
    {A : Type*} [CommMonoid A] (factor : ℕ → A) :
    let single := definition514SingleComponent M Hprev root
    let normalized := definition514NormalizedSingleComponent M Hprev root
    let sigma : Equiv.Perm ℕ := Equiv.swap (M.1.labels root.1) 1
    (∏ line : single.data.incidence.Line, factor (single.labels line)) =
      ∏ line : normalized.data.incidence.Line,
        factor (sigma.symm (normalized.labels line)) := by
  dsimp only
  apply Fintype.prod_congr
  intro line
  exact congrArg factor
    ((Equiv.swap (M.1.labels root.1) 1).symm_apply_apply
      ((definition514SingleComponent M Hprev root).labels line)).symm

/-- The full outside-`Hprev` product written on the exact normalized `T`
family.  Every original physical factor is recovered through the displayed
inverse swap, so this theorem does not conflate the two label
representations. -/
theorem definition514_lineLabel_prod_outsidePrevious_eq_normalized
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {A : Type*} [CommMonoid A] (factor : ℕ → A) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    let normalized := fun root : Definition514SingleRoot M Hprev =>
      definition514NormalizedSingleComponent M Hprev root
    (∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1 else factor (M.1.labels line)) =
      (∏ line : R.data.incidence.Line,
        if R.labels line ∈ Hprev then 1 else factor (R.labels line)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (normalized root).data.incidence.Line,
            factor ((Equiv.swap (M.1.labels root.1) 1).symm
              ((normalized root).labels line)) := by
  calc
    _ = (∏ line : (canonicalComponentRestrictionLabeledMolecule M.1
          (definition514CanonicalResidualComponents M.1 Hprev)).data.incidence.Line,
          if (canonicalComponentRestrictionLabeledMolecule M.1
            (definition514CanonicalResidualComponents M.1 Hprev)).labels line ∈ Hprev
          then 1 else factor ((canonicalComponentRestrictionLabeledMolecule M.1
            (definition514CanonicalResidualComponents M.1 Hprev)).labels line)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (definition514SingleComponent M Hprev root).data.incidence.Line,
            factor ((definition514SingleComponent M Hprev root).labels line) :=
      definition514_lineLabel_prod_outsidePrevious_eq M Hprev factor
    _ = _ := by
      congr 1
      apply Fintype.prod_congr
      intro root
      exact definition514SingleComponent_labelProduct_eq_normalized
        M Hprev root factor

end

end Boltzmann.HardSphere
