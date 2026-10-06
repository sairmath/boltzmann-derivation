module

public import Boltzmann.HardSphere.Section5ComplementConditionalMass
public import Boltzmann.HardSphere.Section5CanonicalProductCoordinates

/-!
# Complementary T mass at fixed native retained molecule coordinates

Only the existing physical line-label change of variables separates this
statement from the literal-subset conditional mass law.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
local instance canonicalMassComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

/-- At AE fixed original molecule coordinates, integrating its literal
complement removes the actual complementary T operator. -/
theorem ae_canonicalComplementOperator_integral
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0)
    (capPositive : 1 ≤ Lambda) (density : Definition51FullConfiguration d N → ℝ)
    (inputL1 : Integrable density volume) :
    ∀ᵐ retained : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      (∫ complement : Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule),
        phaseFiberSumReal (actualSubsetExtendedFlow
          (Finset.univ \ definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
          hd positive Lambda Gamma query) density
          ((canonicalProductCoordinates M bounds d).symm (retained, complement))) =
      ∫ complement : Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule),
        density ((canonicalProductCoordinates M bounds d).symm (retained, complement)) := by
  let lambda := definition510Equation517LabeledMoleculeParticleSubset N M.molecule
  let labels : Fin M.molecule.data.incidence.lineCount ≃ Definition51SubsetLabel lambda :=
    Identity.equivFin.symm.trans
      (definition510Equation517LabeledMoleculeLineLabelEquiv M.molecule (by
        intro label member
        obtain ⟨line, rfl⟩ := (M.molecule.labels.mem_labelSet label).mp member
        exact bounds line))
  let rename := MeasurableEquiv.piCongrLeft
    (fun _ : Fin M.molecule.data.incidence.lineCount => PhasePoint d) labels.symm
  have preserving : MeasurePreserving rename volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : Fin M.molecule.data.incidence.lineCount => PhasePoint d) labels.symm
  have conditional := ae_actualComplementOperator_integral lambda hd positive Lambda Gamma query
    capPositive density inputL1
  filter_upwards [(preserving.symm rename).quasiMeasurePreserving.ae conditional] with retained law
  exact law

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
