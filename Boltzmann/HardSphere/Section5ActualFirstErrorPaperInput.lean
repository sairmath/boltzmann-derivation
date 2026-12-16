module

public import Boltzmann.HardSphere.Section5ActualInitialCorrelationDomination
public import Boltzmann.HardSphere.Section5ActualFullErrorPaperPriorSum

/-!
# The first actual error PAPER input is bounded by the initial tensor

Use the already proved finite-prior PAPER inequality with the whole literal
label set as its previous set. This preserves the original native weight,
flow, epsilon and nonroot integral. The only prior bound is the actual
initial correlation domination; no initial cumulant forest bound is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5GeometricCSourceWeight Section5ActualFullErrorPaperPriorSum
open Definition317ActualGeometricDynamics
open scoped NNReal ENNReal BigOperators
noncomputable section

private def initialAllLabels (M : LabeledMolecule) :
    Fin M.data.incidence.lineCount ≃ {label : ℕ // label ∈ M.labels.labelSet} :=
  Equiv.ofBijective (fun particle =>
    ⟨M.labels ⟨particle⟩, (M.labels.mem_labelSet _).mpr ⟨⟨particle⟩, rfl⟩⟩)
    ⟨by
      intro first second equal
      exact congrArg Identity.val (M.labels.injective (congrArg Subtype.val equal)), by
      intro label
      obtain ⟨line, equal⟩ := (M.labels.mem_labelSet label.1).mp label.2
      refine ⟨line.val, ?_⟩
      exact Subtype.ext equal⟩

private def initialLabelChart (M : LabeledMolecule) (d : ℕ) :
    LabelConfiguration d M.labels.labelSet ≃ᵐ Configuration d M.data.incidence.lineCount :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin M.data.incidence.lineCount => PhasePoint d)
    (initialAllLabels M).symm

private theorem initialLabelChart_apply (M : LabeledMolecule) (d : ℕ)
    (previous : LabelConfiguration d M.labels.labelSet) (particle : Fin M.data.incidence.lineCount) :
    initialLabelChart M d previous particle = previous (initialAllLabels M particle) := by
  have read := MeasurableEquiv.piCongrLeft_apply_apply (initialAllLabels M).symm
    (β := fun _ : Fin M.data.incidence.lineCount => PhasePoint d) previous
    (initialAllLabels M particle)
  rw [Equiv.symm_apply_apply] at read
  exact read

private theorem initialLabelChart_preserving (M : LabeledMolecule) (d : ℕ) :
    MeasurePreserving (initialLabelChart M d)
      (volume : Measure (LabelConfiguration d M.labels.labelSet))
      (volume : Measure (Configuration d M.data.incidence.lineCount)) :=
  volume_measurePreserving_piCongrLeft _ (initialAllLabels M).symm

private theorem initial_allLabels_input (M : LabeledMolecule) {d : ℕ}
    (factor : PhasePoint d → ℝ) (input : Configuration d M.data.incidence.lineCount → ℝ) :
    sourceInput M M.labels.labelSet (Finset.Subset.refl _) factor
      (fun previous => input (initialLabelChart M d previous)) = input := by
  funext initial
  have present (line : M.data.incidence.Line) : M.labels line ∈ M.labels.labelSet :=
    (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  simp only [sourceInput, present, ite_true, Finset.prod_const_one, one_mul]
  apply congrArg input
  funext particle
  rw [initialLabelChart_apply]
  apply congrArg initial
  apply congrArg Identity.val
  apply M.labels.injective
  exact M.labels.linesLabeledByEquiv_symm_label M.labels.labelSet (Finset.Subset.refl _)
    (initialAllLabels M particle)

private theorem initial_tensor_integrable {d N : ℕ} (f0 : OneParticleProbabilityDensity d) :
    Integrable (fun initial : Configuration d N => ∏ particle, (f0 (initial particle)).toReal) := by
  have original := integrable_toReal_of_lintegral_ne_top
    (measurable_productDensity (N := N) f0.measurable_toFun).aemeasurable
    (by rw [lintegral_productDensity_eq_one]; exact ENNReal.one_ne_top)
  simpa only [productDensity, ENNReal.toReal_prod] using original

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s d : ℕ}
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private abbrev firstInputMolecule := (fullErrorRetainedOneLayer retained).molecule

private def firstInputIntegral
    (input : Configuration d (firstInputMolecule retained).data.incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d (firstInputMolecule retained).data) : ℝ :=
  associatedIntegralEpsilonFactor d (firstInputMolecule retained).data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d (firstInputMolecule retained).data,
      phaseFiberSumReal
        (fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
          Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
          (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
          hd positive (parameters.definition57ParametersAt ell).Lambda
          (parameters.definition57ParametersAt ell).Gamma tau (fullErrorRetainedIndex retained) initial *
            input initial)
        (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))

/-- The SAME first error retained PAPER integral consumes the actual
initial-correlation bound. All output L1 used for integration is supplied
by the existing finite-prior producer applied to the integrable tensor. -/
theorem ae_fullErrorInitialCorrelation_le_tensor
    (first : ell.1 = 1)
    (capPositive : 1 ≤ (parameters.definition57ParametersAt ell).Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    ∀ᵐ root : MoleculeRootConfiguration d (fullErrorRetainedOneLayer retained).molecule.data ∂volume,
      firstInputIntegral retained hd positive tau
          (fun initial => |actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive parameters.Lambda parameters.Gamma tau.1
              (ell.1 - 1) f0)
            (fullErrorRetainedOneLayer retained).molecule.data.incidence.lineCount initial|) root ≤
        firstInputIntegral retained hd positive tau
          (fun initial => ∏ particle, (f0 (initial particle)).toReal) root := by
  let M := firstInputMolecule retained
  let factor := fun point : PhasePoint d => (f0 point).toReal
  let correlation := actualSignedCorrelation epsilon
    (fun _ point => (initialSectorDensity epsilon f0 point).toReal) M.data.incidence.lineCount
  let prior := fun previous : LabelConfiguration d M.labels.labelSet =>
    |correlation (initialLabelChart M d previous)|
  let tensor := fun initial : Configuration d M.data.incidence.lineCount =>
    ∏ particle, (f0 (initial particle)).toReal
  let family := fun _ : Unit => fun previous : LabelConfiguration d M.labels.labelSet =>
    tensor (initialLabelChart M d previous)
  have factorL1 : Integrable factor :=
    integrable_toReal_of_lintegral_ne_top f0.measurable_toFun.aemeasurable
      (by rw [f0.lintegral_eq_one]; exact ENNReal.one_ne_top)
  have eachL1 : ∀ i : Unit, Integrable (family i) := fun _ =>
    (initialLabelChart_preserving M d).integrable_comp_of_integrable
      (initial_tensor_integrable f0)
  have eachNonnegative : ∀ (i : Unit) previous, 0 ≤ family i previous := by
    intro i previous
    exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have bound : ∀ᵐ previous : LabelConfiguration d M.labels.labelSet ∂volume,
      prior previous ≤ ∑ i : Unit, family i previous := by
    have pulled := (initialLabelChart_preserving M d).quasiMeasurePreserving.ae
      (ae_actualInitialCorrelation_abs_le_tensor hd positive f0 finite M.data.incidence.lineCount)
    filter_upwards [pulled] with previous law
    simpa only [Fintype.sum_unique, prior, correlation, family, tensor] using law
  have original := ae_fullErrorPaperPriorIntegral_le_finiteSum retained M.labels.labelSet
    (Finset.Subset.refl _) hd positive tau factor (fun _ => ENNReal.toReal_nonneg)
    capPositive f0 finite factorL1 prior (fun _ => abs_nonneg _)
    family eachL1 eachNonnegative bound
  have priorRead : sourceInput M M.labels.labelSet (Finset.Subset.refl _) factor prior =
      fun initial => |correlation initial| :=
    initial_allLabels_input M factor (fun initial => |correlation initial|)
  have tensorRead : sourceInput M M.labels.labelSet (Finset.Subset.refl _) factor (family ()) = tensor :=
    initial_allLabels_input M factor tensor
  have timeZero : ell.1 - 1 = 0 := by omega
  filter_upwards [original] with root law
  simp only [Fintype.sum_unique] at law
  change firstInputIntegral retained hd positive tau
      (sourceInput M M.labels.labelSet (Finset.Subset.refl _) factor prior) root ≤
    firstInputIntegral retained hd positive tau
      (sourceInput M M.labels.labelSet (Finset.Subset.refl _) factor (family ())) root at law
  rw [priorRead, tensorRead] at law
  rw [timeZero]
  change firstInputIntegral retained hd positive tau
      (fun initial => |correlation initial|) root ≤
    firstInputIntegral retained hd positive tau tensor root
  exact law

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
