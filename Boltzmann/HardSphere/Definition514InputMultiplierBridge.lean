module

public import Boltzmann.HardSphere.Definition514ConfigurationInputFactorization
public import Boltzmann.HardSphere.Definition514LocalizedOperatorFactorization

/-!
# Exact input-multiplier bridge on the Definition 5.14 ambient carrier

The actual component operators live on the literal one-based ambient
configuration carrier, whereas the configuration factorization states the input tensor on the
original raw line carrier.  This file supplies the missing representation
bridge.  A one-based ambient configuration is pulled back through the chosen
ambient normalized labeling, and every component reader is proved to evaluate
the same decoded original line.

The canonical product of inherited-label component input multipliers is then
identified with the single global outside-`Hprev` input tensor.  Combining
this identity with the localized operator factorization replaces its abstract multiplier product by that
literal tensor.  Component operators remain arbitrary linear operators: no
operator is identified with a physical flow or Penrose operator, and this
file does not prove (5.58), (5.59), (5.60), or Proposition 5.16.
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

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence) (d : ℕ)

/-- Pull a literal one-based ambient configuration back to the original raw
line carrier through the explicitly supplied normalized ambient chart. -/
def definition514RawConfigurationOfAmbient
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    M.1.data.incidence.Line → PhasePoint d :=
  fun line => z ((definition46ParticleLabelEquivFin
    M.1.data.incidence.lineCount).symm (ambientLabels line))

/-- Every actual component reader evaluates the same original raw line after
the component decoder and the two explicit coordinate charts are applied. -/
theorem definition514ReadComponentConfiguration_eq_raw
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ReadComponentConfiguration M Hprev ambientLabels d part
        componentLabels z =
      fun i => definition514RawConfigurationOfAmbient M ambientLabels d z
        (definition514ComponentLineEmbedding M Hprev part
          (componentLabels.symm i)) := by
  funext i
  unfold definition514ReadComponentConfiguration
  rw [definition514ComponentConfigurationEquiv_symm_restrict_apply]
  rfl

/-- The inherited-label input factor belonging to one actual component.
The component chart is used only to read phase coordinates; physical labels
are never normalized or replaced. -/
def definition514InheritedComponentInputMultiplier
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (factor : ℕ → PhasePoint d → ℝ)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) : ℝ :=
  ∏ line : (definition514ComponentPart M Hprev part).data.incidence.Line,
    if (definition514ComponentPart M Hprev part).labels line ∈ Hprev then 1
    else factor ((definition514ComponentPart M Hprev part).labels line)
      (localZ (componentLabels line))

/-- Pulling a component input factor to the ambient carrier reads exactly the
raw phase coordinate at that component's actual embedded line. -/
theorem definition514ComponentMultiplierOnAmbient_input_apply
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (factor : ℕ → PhasePoint d → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d part
        componentLabels
        (definition514InheritedComponentInputMultiplier M Hprev d part
          componentLabels factor) z =
      ∏ line : (definition514ComponentPart M Hprev part).data.incidence.Line,
        if (definition514ComponentPart M Hprev part).labels line ∈ Hprev then 1
        else factor ((definition514ComponentPart M Hprev part).labels line)
          (definition514RawConfigurationOfAmbient M ambientLabels d z
            (definition514ComponentLineEmbedding M Hprev part line)) := by
  unfold definition514ComponentMultiplierOnAmbient
  unfold definition514InheritedComponentInputMultiplier
  apply Fintype.prod_congr
  intro line
  rw [definition514ReadComponentConfiguration_eq_raw]
  simp only [Equiv.symm_apply_apply]

private abbrev definition514ResidualPart :=
  canonicalComponentRestrictionLabeledMolecule M.1
    (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev definition514SinglePart
    (root : Definition514SingleRoot M Hprev) :=
  definition514SingleComponent M Hprev root

/-- The residual/single component tuple cut from an ambient configuration
reassembles to the exact raw configuration.  This is an equality through
the canonical actual decoder, not a carrier identification. -/
theorem definition514ComponentConfigurationOfAmbient_assembles
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ComponentConfigurationMeasurableEquiv M Hprev d
        ((fun line : (definition514ResidualPart M Hprev).data.incidence.Line =>
            definition514RawConfigurationOfAmbient M ambientLabels d z
              (definition514ComponentLineEmbedding M Hprev none line)),
          fun root line =>
            definition514RawConfigurationOfAmbient M ambientLabels d z
              (definition514ComponentLineEmbedding M Hprev (some root) line)) =
      definition514RawConfigurationOfAmbient M ambientLabels d z := by
  funext line
  let eLine := definition514LineEquivResidualAndSingleComponents M Hprev
  let part := eLine line
  have hline : eLine.symm part = line := eLine.symm_apply_apply line
  rw [← hline]
  rw [definition514ComponentConfigurationMeasurableEquiv_apply_inverseLine]
  cases part <;> rfl

/-- The canonical actual-component multiplier product is literally the
global phase-dependent input tensor over original lines outside `Hprev`.
The reverse order between the singles-first list product and the residual-first
display uses only commutativity of real multiplication. -/
theorem definition514PaperComponentInputMultiplierProduct_eq_original
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (factor : ℕ → PhasePoint d → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
        componentLabels
        (fun part => definition514InheritedComponentInputMultiplier M Hprev d part
          (componentLabels part) factor)
        (definition514PaperComponentOrder M Hprev) z =
      ∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1
        else factor (M.1.labels line)
          (definition514RawConfigurationOfAmbient M ambientLabels d z line) := by
  let componentZ :
      ((definition514ResidualPart M Hprev).data.incidence.Line → PhasePoint d) ×
      (∀ root : Definition514SingleRoot M Hprev,
        (definition514SinglePart M Hprev root).data.incidence.Line → PhasePoint d) :=
    ((fun line => definition514RawConfigurationOfAmbient M ambientLabels d z
        (definition514ComponentLineEmbedding M Hprev none line)),
      fun root line => definition514RawConfigurationOfAmbient M ambientLabels d z
        (definition514ComponentLineEmbedding M Hprev (some root) line))
  have hsplit := definition514_configurationLabelProduct_eq_residual_mul_single
    M Hprev d
      (fun label phase => if label ∈ Hprev then 1 else factor label phase)
      componentZ
  have hassemble : definition514ComponentConfigurationMeasurableEquiv M Hprev d
      componentZ = definition514RawConfigurationOfAmbient M ambientLabels d z := by
    exact definition514ComponentConfigurationOfAmbient_assembles
      M Hprev ambientLabels d z
  dsimp only at hsplit
  rw [hassemble] at hsplit
  rw [definition514PaperComponentMultiplierProductOnAmbient_eq]
  simp_rw [definition514ComponentMultiplierOnAmbient_input_apply]
  exact (mul_comm _ _).trans hsplit.symm

/-- The actual-support separation with its abstract multiplier product
replaced by the literal global input tensor.  The bare component operators
stay in the same paper order and are not commuted or physically identified. -/
theorem definition514PaperLocalizedComponentOperators_input_factorization
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (factor : ℕ → PhasePoint d → ℝ) :
    let parts := definition514PaperComponentOrder M Hprev
    let multiplier := fun part =>
      definition514InheritedComponentInputMultiplier M Hprev d part
        (componentLabels part) factor
    let bare := parts.map fun part =>
      definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
        (componentLabels part) (operator part)
    let input := fun z =>
      ∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1
        else factor (M.1.labels line)
          (definition514RawConfigurationOfAmbient M ambientLabels d z line)
    definition57ComposeOperators
        (definition514LocalizedComponentOperators M Hprev ambientLabels d
          componentLabels operator multiplier parts) =
      (definition57ComposeOperators bare).comp
        (definition57MultiplicationOperator input) := by
  intro parts multiplier bare input
  have hfactor := definition514PaperLocalizedComponentOperators_factorization
    M Hprev ambientLabels d componentLabels operator multiplier
  have hinput : (
      fun z =>
        (∏ root : Definition514SingleRoot M Hprev,
          definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d (some root)
            (componentLabels (some root)) (multiplier (some root)) z) *
          definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d none
            (componentLabels none) (multiplier none) z) = input := by
    funext z
    rw [← definition514PaperComponentMultiplierProductOnAmbient_eq]
    exact definition514PaperComponentInputMultiplierProduct_eq_original
      M Hprev ambientLabels d componentLabels factor z
  rw [hinput] at hfactor
  exact hfactor

end

end Boltzmann.HardSphere
