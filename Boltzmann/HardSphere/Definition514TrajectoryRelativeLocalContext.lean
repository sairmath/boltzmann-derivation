module

public import Boltzmann.HardSphere.Definition514ProjectedDynamicsCertificate

/-!
# A standard local-context interface for the trajectory-relative projection

The projected-certificate module packages each actual component projection under a governing property
that reads the same supplied global certificate history.  Here that rule is
represented through the existing `CMoleculePrescriptionContext` interface:
the component oracle selects the literal canonical restriction of the supplied
global oracle view, and its reduction relation is equality to that selected
view.  The selected Footnote-6 layer index is inherited unchanged.

This is an exact representation bridge, not a semantic construction of the
paper's independently history-local topological reduction.  The local oracle
ignores its local-history argument and depends on the supplied global
certificate.  Consequently the resulting standard-form context and
certificate still do not establish independent component-flow selection,
equation (5.59), the physical Penrose factorization, or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- A complete-component restriction of the ambient C-molecule is again a
C-molecule, on the exact canonical atom carrier. -/
theorem definition514ComponentPart_isCMolecule
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.IsCMolecule := by
  intro atom
  cases part with
  | none =>
      change M.1.data.incidence.atomKind
        ((componentRestrictionAtomNaming M.1.data
          (definition514CanonicalResidualComponents M.1 Hprev)).symm atom).1 = .C
      exact context.isCMolecule _
  | some root =>
      change M.1.data.incidence.atomKind
        ((componentRestrictionAtomNaming M.1.data
          {definition57ExactComponentOfLine M.1 root.1}).symm atom).1 = .C
      exact context.isCMolecule _

/-- The component oracle obtained by restricting the selected view of one
supplied global certificate.  Its relation is the literal graph of that
selection, hence existence and uniqueness are proved without an extra
hypothesis. -/
def definition514TrajectoryRelativeComponentReductionOracle
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev)) :
    UniqueCMoleculePrefixReductionOracle d
      (definition514ComponentPart M Hprev part).data epsilon tau where
  reduces := fun terminal _localHistory candidate =>
    candidate = definition514RestrictPrefixReductionView M Hprev part
      (context.reductionOracle.view terminal (certificate.history terminal))
  layerIndex := fun terminal _localHistory =>
    context.reductionOracle.layerIndex terminal (certificate.history terminal)
  view := fun terminal _localHistory =>
    definition514RestrictPrefixReductionView M Hprev part
      (context.reductionOracle.view terminal (certificate.history terminal))
  view_reduces := by
    intro terminal localHistory
    rfl
  view_unique := by
    intro terminal localHistory candidate hcandidate
    exact hcandidate
  zeroLayer_empty := by
    intro terminal localHistory hzero
    have hglobal := context.reductionOracle.zeroLayer_empty terminal
      (certificate.history terminal) hzero
    rw [hglobal]
    simp [definition514RestrictPrefixReductionView,
      definition514RestrictCompletedAtoms]

/-- The existing context record specialized to the trajectory-relative
component oracle.  Structural well-formedness and the C-molecule condition
come from the actual canonical restriction, not from assumed local data. -/
def definition514TrajectoryRelativeComponentContext
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev)) :
    CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau where
  dimension_at_least_two := context.dimension_at_least_two
  epsilon_pos := context.epsilon_pos
  tau_pos := context.tau_pos
  moleculeWellFormed := (definition514ComponentPart M Hprev part).wellFormed
  isCMolecule := definition514ComponentPart_isCMolecule M Hprev context part
  reductionOracle := definition514TrajectoryRelativeComponentReductionOracle
    M Hprev context ambientLabels z0 certificate part

/-- On a displayed local pair, the standard component-context Boolean is
exactly the projected certificate's ambient-history pullback. -/
theorem definition514TrajectoryRelativeComponentGoverningProperty_mk
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (terminal : ℝ≥0)
    (localHistory : AdmissibleHistory d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount
        epsilon terminal)
    (first second : Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (hne : first ≠ second) :
    moleculePrescribedGoverningProperty
        (definition514TrajectoryRelativeComponentContext M Hprev context
          ambientLabels z0 certificate part) componentLabels terminal
        localHistory (distinctParticlePair first second hne) =
      definition514ProjectedGoverningProperty M Hprev context ambientLabels z0
        certificate part componentLabels terminal localHistory
        (distinctParticlePair first second hne) := by
  let firstLine := componentLabels.symm first
  let secondLine := componentLabels.symm second
  have hline : firstLine ≠ secondLine :=
    componentLabels.symm.injective.ne hne
  have hgate := definition514SelectedPrefixGate_eq M Hprev context ambientLabels
    part componentLabels terminal (certificate.history terminal) firstLine
      secondLine hline
  change decide (MoleculePrescribedGateForReductionView
      (definition514ComponentPart M Hprev part).data componentLabels
      (definition514RestrictPrefixReductionView M Hprev part
        (context.reductionOracle.view terminal (certificate.history terminal)))
      (distinctParticlePair first second hne)) =
    moleculePrescribedGoverningProperty context ambientLabels terminal
      (certificate.history terminal)
      (definition514MapComponentPairToAmbient M Hprev ambientLabels part
        componentLabels (distinctParticlePair first second hne))
  rw [definition514MapComponentPairToAmbient_mk]
  have hambientPair :
      distinctParticlePair
          (definition514ComponentIndexEmbedding M Hprev ambientLabels part
            componentLabels first)
          (definition514ComponentIndexEmbedding M Hprev ambientLabels part
            componentLabels second)
          ((definition514ComponentIndexEmbedding M Hprev ambientLabels part
            componentLabels).injective.ne hne) =
        distinctParticlePair
          (ambientLabels (definition514ComponentLineEmbedding M Hprev part
            firstLine))
          (ambientLabels (definition514ComponentLineEmbedding M Hprev part
            secondLine))
          (ambientLabels.injective.ne
            ((definition514ComponentLineEmbedding M Hprev part).injective.ne
              hline)) := by
    apply Subtype.ext
    rfl
  rw [hambientPair]
  simpa only [firstLine, secondLine, Equiv.apply_symm_apply] using hgate

/-- Extensional equality of the standard component-context rule and the
trajectory-relative ambient-history pullback, for every unordered pair. -/
theorem definition514TrajectoryRelativeComponentGoverningProperty_eq
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    moleculePrescribedGoverningProperty
        (definition514TrajectoryRelativeComponentContext M Hprev context
          ambientLabels z0 certificate part) componentLabels =
      definition514ProjectedGoverningProperty M Hprev context ambientLabels z0
        certificate part componentLabels := by
  apply ModifiedGoverningProperty.ext
  intro terminal localHistory pair
  rcases pair with ⟨pair, hpair⟩
  induction pair using Sym2.inductionOn with
  | _ first second =>
      have hne : first ≠ second := by simpa using hpair
      rw [show (⟨Sym2.mk first second, hpair⟩ : DistinctParticlePair
          (definition514ComponentPart M Hprev part).data.incidence.lineCount) =
        distinctParticlePair first second hne by rfl]
      exact definition514TrajectoryRelativeComponentGoverningProperty_mk
        M Hprev context ambientLabels z0 certificate part componentLabels
          terminal localHistory first second hne

/-- The projected certificate can therefore be exposed with the standard
`moleculePrescribedGoverningProperty` syntax for the explicit
trajectory-relative component context. -/
def definition514TrajectoryRelativeMoleculePrescribedCertificate
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty
        (definition514TrajectoryRelativeComponentContext M Hprev context
          ambientLabels z0 certificate part) componentLabels)
      (definition514ProjectedInitialConfiguration M Hprev ambientLabels part
        componentLabels z0) := by
  rw [definition514TrajectoryRelativeComponentGoverningProperty_eq M Hprev
    context ambientLabels z0 certificate part componentLabels]
  exact definition514ProjectedDynamicsCertificate M Hprev context ambientLabels
    z0 certificate part componentLabels

end

end Boltzmann.HardSphere
