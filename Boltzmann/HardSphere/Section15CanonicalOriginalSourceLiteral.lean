module

public import Boltzmann.HardSphere.Section15CanonicalOriginalSource
public import Boltzmann.Molecule.Cutting.Section15ComponentLiteralPartition

/-!
# Actual literal component cutting from a constructed original E-history source

Source: Proposition 15.1 and the actual canonical collision-word construction.
The positive original grid source, its physical labels, prescribed reduction
and fullness are all CONSTRUCTED. The same original E certificate is passed
to the component collision bound with reflexive trajectory equality.

The conclusion keeps the literal original equation-(7.8) input of the actual
canonical single-component target and its genuine reader/cut-tree/count
carriers. No component gain, target realization, ambient full or native
connectedness, oracle, or label-agreement hypothesis is supplied.

Pointwise regularity, a positive grid query without terminal collision, the
original gamma/rank regime, density/link-factor data and independent BFK
subsystem input remain explicit. This neither covers arbitrary query times
nor identifies this component with the top-layer exact-root (3.20) factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule ComponentRestrictionConstruction
open scoped NNReal
noncomputable section

variable {d N : ℕ} {initial : Configuration d N} {query : ℝ≥0}
  (parameters : Proposition325Parameters)
  (certificate : ExtendedDynamicsCertificate parameters.epsilon initial)
  (regular : RegularTrajectoryOn parameters.epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell)
  (queryAtGrid : query = (ell : ℝ≥0) * parameters.tau.1)
  (noTerminalCollision : ¬ CollisionAt parameters.epsilon certificate.trajectory query)
  (input : SubintervalSubsystemBFKInput)

include parameters certificate regular ell ellPositive queryAtGrid noTerminalCollision input

/-- One actual component of the constructed ORIGINAL E-history has the
full finite literal-Q splitting, native classification and paper gain. -/
theorem section15CanonicalOriginalComponentLiteralInputPartition :
    let sourceView := certificate.section15CanonicalOriginalView regular ell ellPositive
      parameters.tau queryAtGrid noTerminalCollision
    let sourceReduction : PrescribedTopologicalReduction sourceView.data parameters.epsilon
        certificate.trajectory parameters.tau.1 query :=
      certificate.section15CanonicalOriginalReduction regular ell ellPositive parameters.tau
        queryAtGrid noTerminalCollision
    let _sourceLabels : Definition43PositiveParticleLabelAgreement sourceView sourceReduction :=
      certificate.section15CanonicalOriginalReduction_particleLabels regular ell ellPositive
        parameters.tau queryAtGrid noTerminalCollision
    let sourceFull : sourceView.data.incidence.IsFull :=
      certificate.section15CanonicalOriginalView_full regular ell ellPositive parameters.tau
        queryAtGrid noTerminalCollision
    ∀ component : sourceView.data.incidence.MoleculeComponent,
    let target := componentRestrictionData sourceView.data sourceView.wellFormed {component}
    let actual := canonicalComponentRestrictionRealization sourceView.wellFormed {component}
    let targetFull := section15Component_full sourceView.wellFormed {component} sourceFull
    ∀ (lineLabels : NormalizedLineLabeling target.incidence)
      (fA : ApproximateOneParticleDensity d)
      (initialLinks : AdmissibleInitialLinkFactor (d := d) actual.targetWellFormed
        lineLabels parameters.epsilon),
    section15FinalD d * section15FinalScale d (section15FinalD d - 1) < parameters.Gamma →
    ((parameters.Gamma : ℤ) <
        target.incidence.recollisionNumber actual.targetWellFormed.bondOrientation Finset.univ ∧
      target.incidence.recollisionNumber actual.targetWellFormed.bondOrientation Finset.univ ≤
        2 * (parameters.Gamma : ℤ)) →
    Section15NativeInputCutting target d parameters.epsilon targetFull actual.targetWellFormed.bondOrientation
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input targetFull
          (by change 1 ≤ sourceView.data.layers.bounds.ellLo; rw [sourceReduction.firstLayer_eq_one])
          lineLabels parameters.tau fA initialLinks)) parameters.Cstar := by
  intro sourceView sourceReduction sourceLabels sourceFull component target actual targetFull
    lineLabels fA initialLinks gammaLarge rankWindow
  exact section15ComponentLiteralInputPartition (d := d) (N := N)
    (trajectory := certificate.trajectory) (terminal := query) (initial := initial)
    parameters sourceView sourceReduction sourceLabels
    certificate rfl input sourceFull component lineLabels fA initialLinks gammaLarge rankWindow

end
end Boltzmann.HardSphere.Section15
