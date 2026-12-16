module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedCoordinateIntegral
public import Boltzmann.HardSphere.Remark513Equation532Integral

/-!
# Normalized finite coordinates for a physical retained representative

The retained-coordinate chart first reindexes the literal physical labels in
`p(M)` by the molecule's particle-line carrier.  Equation (5.32), by contrast,
evaluates its operator on `Fin |M|_p` coordinates chosen by a supplied
`NormalizedLineLabeling`.  This file composes the two exact reindexings and
proves that assembling fixed root and variable non-root coordinates agrees
with `assembleMoleculeConfiguration` pointwise.

The result is independent of any Penrose or flow identity.  It is a carrier
bridge for a fixed raw retained representative and an explicit finite chart;
no quotient-dependent representative is selected.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-- Reindex a retained physical configuration first by molecule lines and
then by an explicit normalized finite line chart. -/
def definition538PhysicalRetainedNormalizedConfiguration
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained))) :
    Boltzmann.Configuration d retained.1.data.incidence.lineCount :=
  finiteLabelConfigurationEquiv labels
    (definition538PhysicalRetainedLineConfigurationMeasurableEquiv
      d retained configuration)

/-- At the finite coordinate assigned to a molecule line, the normalized
configuration reads the literal retained coordinate carrying that line's
physical label. -/
@[simp]
theorem definition538PhysicalRetainedNormalizedConfiguration_apply_line
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)))
    (line : retained.1.data.incidence.Line) :
    definition538PhysicalRetainedNormalizedConfiguration retained labels
        configuration (labels line) =
      configuration
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm line) := by
  unfold definition538PhysicalRetainedNormalizedConfiguration
  change
    definition538PhysicalRetainedLineConfigurationMeasurableEquiv
        d retained configuration (labels.symm (labels line)) = _
  rw [labels.symm_apply_apply]
  have evaluated :=
    definition538PhysicalRetainedLineConfigurationMeasurableEquiv_apply
      retained configuration
        ((definition538PhysicalRetainedComplementLabelLineEquiv
          retained).symm line)
  simpa using evaluated

/-- The physical root/non-root inverse chart followed by normalized finite
reindexing is exactly the standard molecule configuration assembly. -/
theorem
    definition538PhysicalRetainedNormalizedConfiguration_assembleRootNonroot
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (parts : MoleculeRootConfiguration d retained.1.data ×
      MoleculeNonrootConfiguration d retained.1.data) :
    definition538PhysicalRetainedNormalizedConfiguration retained labels
        (definition538PhysicalRetainedAssembleRootNonrootConfiguration
          retained parts) =
      assembleMoleculeConfiguration labels parts := by
  funext index
  let line : retained.1.data.incidence.Line := labels.symm index
  have lineIndex : labels line = index := labels.apply_symm_apply index
  rw [← lineIndex,
    definition538PhysicalRetainedNormalizedConfiguration_apply_line]
  by_cases root : retained.1.data.layers.IsRootLine line
  · let rootLine : RootLine retained.1.data.layers := ⟨line, root⟩
    calc
      definition538PhysicalRetainedAssembleRootNonrootConfiguration retained
          parts
          ((definition538PhysicalRetainedComplementLabelLineEquiv
            retained).symm line) =
        parts.1 rootLine := by
          exact
            definition538PhysicalRetainedAssembleRootNonrootConfiguration_root
              retained parts rootLine
      _ = assembleMoleculeConfiguration labels parts (labels line) := by
        symm
        exact assembleMoleculeConfiguration_root_apply labels parts.1 parts.2
          rootLine
  · let nonrootLine : NonrootLine retained.1.data.layers := ⟨line, root⟩
    calc
      definition538PhysicalRetainedAssembleRootNonrootConfiguration retained
          parts
          ((definition538PhysicalRetainedComplementLabelLineEquiv
            retained).symm line) =
        parts.2 nonrootLine := by
          exact
            definition538PhysicalRetainedAssembleRootNonrootConfiguration_nonroot
              retained parts nonrootLine
      _ = assembleMoleculeConfiguration labels parts (labels line) := by
        symm
        exact assembleMoleculeConfiguration_nonroot_apply labels parts.1 parts.2
          nonrootLine

/-- Pull a finite-coordinate integrand back to the literal physical retained
carrier through the exact normalized chart. -/
def definition538PhysicalRetainedNormalizedPullback
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (integrand : Boltzmann.Configuration d
      retained.1.data.incidence.lineCount → ℝ) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)) → ℝ :=
  fun configuration ↦ integrand
    (definition538PhysicalRetainedNormalizedConfiguration retained labels
      configuration)

/-- On a fixed root slice, the physical pullback is pointwise the exact
equation-(5.32) root/non-root assembly in the supplied normalized chart. -/
@[simp]
theorem definition538PhysicalRetainedNormalizedPullback_nonrootSlice
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (integrand : Boltzmann.Configuration d
      retained.1.data.incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d retained.1.data)
    (nonroot : MoleculeNonrootConfiguration d retained.1.data) :
    definition538PhysicalRetainedNonrootSlice retained
        (definition538PhysicalRetainedNormalizedPullback retained labels
          integrand) root nonroot =
      integrand (assembleMoleculeConfiguration labels (root, nonroot)) := by
  unfold definition538PhysicalRetainedNonrootSlice
  unfold definition538PhysicalRetainedNormalizedPullback
  rw [definition538PhysicalRetainedNormalizedConfiguration_assembleRootNonroot]

/-- The corresponding non-root integrals are literally equal.  This theorem
is only a carrier change: it assumes no operator identity and needs no hidden
integrability claim because the two integrands are pointwise equal. -/
theorem definition538_integral_physicalRetainedNormalizedPullback_nonrootSlice
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (integrand : Boltzmann.Configuration d
      retained.1.data.incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d retained.1.data) :
    (∫ nonroot : MoleculeNonrootConfiguration d retained.1.data,
        definition538PhysicalRetainedNonrootSlice retained
          (definition538PhysicalRetainedNormalizedPullback retained labels
            integrand) root nonroot ∂volume) =
      ∫ nonroot : MoleculeNonrootConfiguration d retained.1.data,
        integrand (assembleMoleculeConfiguration labels (root, nonroot))
          ∂volume := by
  apply integral_congr_ae
  filter_upwards with nonroot
  exact
    definition538PhysicalRetainedNormalizedPullback_nonrootSlice retained
      labels integrand root nonroot

end

end Boltzmann.HardSphere
