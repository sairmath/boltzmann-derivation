module

public import Boltzmann.Molecule.Cutting.ToyScheduledInput
public import Boltzmann.Molecule.AssociatedIntegralNaturality
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Nonempty scheduled literal-input support with a finite-mass density

A time-independent product of position and velocity Gaussians is an actual
measurable `ApproximateOneParticleDensity`, strictly positive everywhere
and integrable over the complete phase space. The existing canonical
line chart and admissible per-link boundary constructor instantiate the
original input types. With no actual links, the existing literal-input
identity gives nonempty selected support on the same scheduled reader.

The resulting singleton/complement split retains the original real
integrated coordinates, original bottom times, printed-minus phases and
epsilon. Its entire selected support has the existing all-33 goodness.
No approximation equation, physical trajectory, Delta-supported reader,
positive-measure branch or nonzero associated operator is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory
open scoped NNReal

noncomputable section

/-- A finite-mass density decaying in both position and velocity. It is an
instance of the existing measurable input type, not a claimed PDE solution. -/
def toyScheduledGaussianDensity (d : ℕ) : ApproximateOneParticleDensity d where
  toFun := fun _ z => Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2)
  measurable_phase := by
    intro time
    fun_prop

/-- Every actual time and phase has strictly positive density. -/
theorem toyScheduledGaussianDensity_pos (d : ℕ) (time : ℝ≥0) (z : Boltzmann.PhasePoint d) :
    0 < toyScheduledGaussianDensity d time z :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- The full phase-space mass is finite, including the position integral.
This is the product of the two existing integrable Euclidean Gaussians. -/
theorem toyScheduledGaussianDensity_integrable (d : ℕ) (time : ℝ≥0) :
    Integrable (toyScheduledGaussianDensity d time) volume := by
  have hgauss : Integrable (fun x : Boltzmann.Velocity d => Real.exp (-‖x‖ ^ 2)) volume := by
    have hcomplex := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Boltzmann.Velocity d) (b := (1 : ℂ)) (by norm_num) 0 0
    refine hcomplex.norm.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  exact hgauss.mul_prod hgauss

namespace MoleculeData

/-- Actual native input witnesses give a nonempty selected literal-Q
support, with both measurable branches and whole-support goodness.
The canonical normalized chart does not alter any external molecule labels. -/
theorem toy_scheduledGaussian_literalBranch_nonempty
    (data : MoleculeData) (h : data.WellFormed) (hfull : data.IsFull)
    (hC : data.incidence.IsCMolecule) (hpositive : 1 ≤ data.layers.bounds.ellLo)
    (hlinks : data.incidence.linkCount = 0)
    (schedule : data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (hsmall : initialLinkFarFactor d epsilon ≤
      (tau.1 : ℝ) / (data.incidence.atomCount + 1 : ℝ)) :
    let labels := MoleculeDataIso.canonicalNormalizedLineLabeling data
    let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := d)
      h labels epsilon (fun _ => InitialLinkBoundaryConvention.near)
    let reader := data.incidence.toyScheduledGoodnessReader data.layers schedule tau d hd
    let Q := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull hpositive labels tau
        (toyScheduledGaussianDensity d) initialLinks)
    let coordinates := data.incidence.toyFullRealAssociatedReaderEquiv hfull d
    let cell := coordinates ⁻¹' {reader}
    MeasurableSet cell ∧ Measurable (cell.indicator Q) ∧ Measurable (cellᶜ.indicator Q) ∧
      cell.indicator Q + cellᶜ.indicator Q = Q ∧
      data.incidence.ToyAllThirtyThreeGood data.layers d epsilon
        (coordinates '' Function.support (cell.indicator Q)) ∧
      (coordinates '' Function.support (cell.indicator Q)).Nonempty := by
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling data
  let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := d)
    h labels epsilon (fun _ => InitialLinkBoundaryConvention.near)
  let reader := data.incidence.toyScheduledGoodnessReader data.layers schedule tau d hd
  obtain ⟨hcell, hsplit, hgood, hnonempty⟩ :=
    data.toy_scheduledReader_literalBranch h hfull hC hpositive hlinks schedule tau d hd epsilon
      labels (toyScheduledGaussianDensity d) initialLinks hsmall
  have hQ := measurable_definition73RealTimeZeroExtension
    (measurable_definition73FullLiteralEquation78Input hfull hpositive labels tau
      (toyScheduledGaussianDensity d) initialLinks)
  obtain ⟨hselected, hcomplement⟩ := data.incidence.toy_reader_singleton_branches_measurable
    hfull d _ hQ reader
  exact ⟨hcell, hselected, hcomplement, hsplit, hgood,
    hnonempty.mpr (fun edge => (toyScheduledGaussianDensity_pos d
      (definition73BottomEndStartTime hpositive tau edge)
      (associatedInputQMLiteralEquation78Phase hpositive tau reader.1 edge)).ne')⟩

end MoleculeData

end
end Boltzmann.Molecule
