module

public import Boltzmann.Molecule.Section14ZeroOrderTransport
public import Boltzmann.Molecule.Section14PhysicalInputNormalization

/-!
# The actual zero-order physical integral in (14.6)

Use the original prescribed operator, its original reduction indicator,
the literal input Q, the epsilon prefactor and the actual non-root product
volume. The resulting signed and absolute integrals are precisely the
previous-layer density transported freely for one layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory
open scoped BigOperators NNReal
noncomputable section

variable {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (exactT : MoleculeData.ExactIsTRepresentative parameters M)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (atoms : M.data.incidence.atomCount = 0)
  {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity d}
  (realization : AssociatedIntegralRealization d epsilon tau fA M)

include exactT rhoZero atoms

private theorem epsilon_factor : associatedIntegralEpsilonFactor d M.data epsilon = 1 := by
  letI := section14_zeroOrder_nonroot_empty exactT rhoZero atoms
  have count : M.data.layers.nonrootLineNumber = 0 := by
    rw [← fintypeCard_nonrootLine]
    exact Fintype.card_eq_zero
  simp only [associatedIntegralEpsilonFactor, associatedIntegralEpsilonExponent,
    count, mul_zero, Nat.cast_zero, neg_zero, zpow_zero]

private theorem input_at_inverse (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d M.data) :
    associatedInputQ realization.lowestLayerPositive realization.flow.dynamics.labels tau fA
      realization.initialLinks
      (fun particle => Kinetic.freeTransport (-(tau.val : ℝ))
        (assembleMoleculeConfiguration realization.flow.dynamics.labels ((fun _ => phase), nonroot) particle)) =
      fA (((M.data.layers.bounds.ellLo - 1 : ℕ) : ℝ≥0) * tau.val)
        (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  letI := section14_zeroOrder_nonroot_empty exactT rhoZero atoms
  have root (line : M.data.incidence.Line) : M.data.layers.IsRootLine line := by
    by_contra notRoot
    exact isEmptyElim (⟨line, notRoot⟩ : NonrootLine M.data.layers)
  have atLine (line : M.data.incidence.Line) :
      assembleMoleculeConfiguration realization.flow.dynamics.labels ((fun _ => phase), nonroot)
        (realization.flow.dynamics.labels line) = phase :=
    assembleMoleculeConfiguration_root_apply realization.flow.dynamics.labels
      (fun _ => phase) nonroot ⟨line, root line⟩
  rw [section14_associatedInputQ_eq_line_product (exactT.1.trans exactT.2.1.symm) exactT.2.2.1]
  simp_rw [atLine]
  simp only [Finset.prod_const, Finset.card_univ, Identity.card,
    section14_zeroOrder_line_count exactT rhoZero atoms, pow_one]

/-- The signed original (3.11) integral of every actual zero-order leading
molecule is the free input term of (14.6), at every fixed root phase. -/
theorem section14_zeroOrder_physicalIntegral (hd : 2 ≤ d) (positive : 0 < epsilon)
    (phase : PhasePoint d) :
    associatedMoleculeIntegral realization.flow realization.reducesToM
      realization.lowestLayerPositive tau fA realization.initialLinks realization.convergence
      (fun _ => phase) =
      fA (((M.data.layers.bounds.ellLo - 1 : ℕ) : ℝ≥0) * tau.val)
        (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  letI := section14_zeroOrder_nonroot_empty exactT rhoZero atoms
  rw [associatedMoleculeIntegral, associatedIntegralOfInput, epsilon_factor exactT rhoZero atoms, one_mul]
  simp_rw [section14_zeroOrder_signedTransport exactT rhoZero atoms hd positive realization,
    input_at_inverse exactT rhoZero atoms realization phase]
  rw [MeasureTheory.Measure.volume_pi_eq_dirac]
  simp only [integral_dirac]

/-- The original unsigned (3.12) integral is the absolute value of that
same free input, with the absolute value applied to the full original Q. -/
theorem section14_zeroOrder_absolutePhysicalIntegral (hd : 2 ≤ d) (positive : 0 < epsilon)
    (phase : PhasePoint d) :
    absoluteAssociatedMoleculeIntegral realization.flow realization.reducesToM
      realization.lowestLayerPositive tau fA realization.initialLinks realization.convergence
      (fun _ => phase) =
      |fA (((M.data.layers.bounds.ellLo - 1 : ℕ) : ℝ≥0) * tau.val)
        (Kinetic.freeTransport (-(tau.val : ℝ)) phase)| := by
  letI := section14_zeroOrder_nonroot_empty exactT rhoZero atoms
  rw [absoluteAssociatedMoleculeIntegral, absoluteAssociatedIntegralOfInput,
    epsilon_factor exactT rhoZero atoms, one_mul]
  simp_rw [section14_zeroOrder_absoluteTransport exactT rhoZero atoms hd positive realization,
    input_at_inverse exactT rhoZero atoms realization phase]
  rw [MeasureTheory.Measure.volume_pi_eq_dirac]
  simp only [integral_dirac]

end
end Boltzmann.Molecule
