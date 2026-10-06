module

public import Boltzmann.HardSphere.Definition514AmbientComponentConfigurationSupports

/-!
# Carrier-exact lifted component operators for Definition 5.14

The component-support module constructs every actual inherited-label support
and the exact configuration equivalence from that component to its ambient
restricted coordinates.  This file packages the resulting operator lift on the original
zero-based normalized configuration carrier.  It also proves, without any
dynamics assumption, that an ordered block of lifted multiplication
operators is multiplication by the ordered product of the actual local
component factors.

This defines the correctly typed right-hand carrier for a future proof of
(5.59).  It does not identify any lifted operator with a molecule-prescribed
flow or Penrose operator, assert flow/reduction locality, or prove (5.58),
(5.59), (5.61), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- Read the actual local component configuration from an original normalized
ambient configuration, through both specified charts and the canonical line
decoder. -/
def definition514ComponentConfigurationAt (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (z : Configuration d M.1.data.incidence.lineCount) :
    Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount :=
  fun i => z (ambientLabels
    (definition514ComponentLineEmbedding M Hprev part (componentLabels.symm i)))

/-- Lift an arbitrary operator on one actual inherited-label component to
the original molecule's normalized configuration carrier.  The definition
uses the existing equation-(5.29) restricted-coordinate lift and both explicit
configuration equivalences from the component-support module. -/
def definition514LiftedComponentOperator (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (operator : Definition57LinearOperator
      (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount)) :
    Definition57LinearOperator (Configuration d M.1.data.incidence.lineCount) :=
  definition57ConjugateLinearOperator
    (definition51FullConfigurationEquiv d M.1.data.incidence.lineCount)
    (Definition510Equation529RetainedBoundary.liftPartialLinearOperator
      (definition514ComponentParticleSubset M Hprev ambientLabels part)
      (definition57ConjugateLinearOperator
        (definition514ComponentConfigurationEquiv M Hprev ambientLabels d part
          componentLabels) operator))

/-- The packaged lift of component multiplication evaluates at the exact
local configuration read by `definition514ComponentConfigurationAt`. -/
theorem definition514LiftedComponentMultiplication_apply (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition514LiftedComponentOperator M Hprev d ambientLabels part
        componentLabels (definition57MultiplicationOperator multiplier) f z =
      multiplier (definition514ComponentConfigurationAt M Hprev d ambientLabels
        part componentLabels z) * f z :=
  definition514_liftedComponentMultiplication_normalized_apply
    M Hprev ambientLabels d part componentLabels multiplier f z

/-- The ordered list of actual lifted component multiplications on one common
ambient carrier.  Repetitions are retained rather than silently removed. -/
def definition514LiftedComponentMultiplicationOperators (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev))) :
    List (Definition57LinearOperator
      (Configuration d M.1.data.incidence.lineCount)) :=
  parts.map fun part => definition514LiftedComponentOperator M Hprev d
    ambientLabels part (componentLabels part)
      (definition57MultiplicationOperator (multiplier part))

/-- Pointwise product of the same ordered local component multipliers. -/
def definition514LiftedComponentMultiplierProduct (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev))) :
    Configuration d M.1.data.incidence.lineCount → ℝ :=
  fun z => (parts.map fun part => multiplier part
    (definition514ComponentConfigurationAt M Hprev d ambientLabels part
      (componentLabels part) z)).prod

/-- An ordered composition of the actual lifted component multiplications is
exactly multiplication by their pointwise ordered product.  This is pure
common-carrier algebra; it does not turn any physical flow into a multiplier. -/
theorem definition514ComposeLiftedComponentMultiplications_eq (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev))) :
    definition57ComposeOperators
        (definition514LiftedComponentMultiplicationOperators M Hprev d
          ambientLabels componentLabels multiplier parts) =
      definition57MultiplicationOperator
        (definition514LiftedComponentMultiplierProduct M Hprev d
          ambientLabels componentLabels multiplier parts) := by
  induction parts with
  | nil =>
      apply LinearMap.ext
      intro f
      funext z
      simp [definition514LiftedComponentMultiplicationOperators,
        definition514LiftedComponentMultiplierProduct,
        definition57MultiplicationOperator]
  | cons first rest ih =>
      apply LinearMap.ext
      intro f
      funext z
      change definition514LiftedComponentOperator M Hprev d ambientLabels first
          (componentLabels first)
          (definition57MultiplicationOperator (multiplier first))
          (definition57ComposeOperators
            (definition514LiftedComponentMultiplicationOperators M Hprev d
              ambientLabels componentLabels multiplier rest) f) z = _
      rw [definition514LiftedComponentMultiplication_apply, ih]
      change multiplier first
          (definition514ComponentConfigurationAt M Hprev d ambientLabels first
            (componentLabels first) z) *
          (definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
            componentLabels multiplier rest z * f z) =
        definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
          componentLabels multiplier (first :: rest) z * f z
      simp only [definition514LiftedComponentMultiplierProduct,
        List.map_cons, List.prod_cons]
      ring

end

end Boltzmann.HardSphere
