module

public import Boltzmann.HardSphere.Section5MarkedActualInputProduct
public import Boltzmann.HardSphere.Section5RetainedNativeContraction
public import Boltzmann.HardSphere.Section5ActualCorrelationMarkedInput

/-!
# The original retained operator in marked native coordinates

Keep the original retained raw flow and complete signed multiplier, changing
only its physical line coordinates. The proved physical output identity
then gives the actual marked component product on native output measure.
The original retained contraction supplies joint L1 for the next nonroot
integral; no exceptional fixed complementary slice is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section
local instance nativeProductComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev whole := markedActualRootedOneLayer split small
private abbrev original := retainedCanonicalOneLayer split
private def rootedIso : PhysicalLabeledMoleculeIso (original split).molecule (whole split small).molecule :=
  (canonicalSourceSplit split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)

variable {d : ℕ}
private def nativeChart : Configuration d (whole split small).molecule.data.incidence.lineCount ≃ᵐ
    Configuration d (original split).molecule.data.incidence.lineCount where
  toEquiv := (rootedIso split small roots).dataIso.configurationEquiv d
  measurable_toFun := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  measurable_invFun := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

private theorem nativeChart_preserving : MeasurePreserving (nativeChart (d := d) split small roots) := by
  let iso := (rootedIso split small roots).dataIso
  convert volume_measurePreserving_piCongrLeft
    (fun _ : Fin (original split).molecule.data.incidence.lineCount => PhasePoint d) iso.lineFinEquiv.symm using 1 <;> rfl

private theorem nativeChart_read (initial : Definition51FullConfiguration d N) :
    nativeChart split small roots
        (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial) =
      canonicalPhysicalInput (original split) (retainedCanonical_labelBounds split) initial :=
  (canonicalPhysicalInput_physical (retainedCanonical_labelBounds split) (markedActualRootedBounds split small roots)
    (rootedIso split small roots) initial).symm

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The original full signed retained operator, with its original raw fibers,
read in the actual marked molecule's physical line coordinates. -/
def markedActualNativeRetainedOperator
    (density : Configuration d (whole split small).molecule.data.incidence.lineCount → ℝ)
    (output : Configuration d (whole split small).molecule.data.incidence.lineCount) : ℝ :=
  phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split)
      Identity.equivFin hd positive tau initial tau.1)
    (fun initial => retainedNativePenroseWeight hd positive tau split small initial *
      density ((nativeChart split small roots).symm initial))
    (nativeChart split small roots output)

/-- One physical output conull set reads the original signed source operator
as this native retained operator, before every marked native input density. -/
theorem ae_sourceRetainedOperator_native_read :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Configuration d (whole split small).molecule.data.incidence.lineCount → ℝ,
        phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
          (fun initial => sourceRetainedOrderedFactor hd positive tau split initial *
            density (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial)) output =
        markedActualNativeRetainedOperator split small roots hd positive tau density
          (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output) := by
  let flow := canonicalGeometricUpdate (original split) (retainedCanonicalDeletion split)
    (retainedCanonical_labelBounds split) hd positive tau tau.1
  let chart := canonicalProductCoordinates (original split) (retainedCanonical_labelBounds split) d
  have weights := ae_retainedCanonicalSignedWeight_eq_local hd positive tau split small
  have badNull := canonicalGeometricUpdate_null_image (original split) (retainedCanonicalDeletion split)
    (retainedCanonical_labelBounds split) hd positive tau tau.1
    {initial | retainedCanonicalSignedWeight hd positive tau split initial ≠
      retainedLocalSignedWeight hd positive tau split small initial} (ae_iff.mp weights)
  filter_upwards [ae_sourceRetainedOperator_eq_canonical hd positive tau split,
    measure_eq_zero_iff_ae_notMem.mp badNull] with output source avoids
  intro density
  rw [source]
  have localize : phaseFiberSumReal flow
      (fun initial => retainedCanonicalSignedWeight hd positive tau split initial *
        density (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial)) output =
    phaseFiberSumReal flow
      (fun initial => retainedLocalSignedWeight hd positive tau split small initial *
        density (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial)) output := by
    apply tsum_congr
    intro initial
    have equal : retainedCanonicalSignedWeight hd positive tau split initial.1 =
        retainedLocalSignedWeight hd positive tau split small initial.1 := by
      by_contra different
      exact avoids ⟨initial.1, different, initial.2⟩
    exact congrArg (fun weight => weight * density
      (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial.1)) equal
  refine localize.trans ?_
  have frozen := canonicalOperator_fixedComplement (original split) (retainedCanonicalDeletion split)
    (retainedCanonical_labelBounds split) hd positive tau tau.1
    (fun initial => retainedLocalSignedWeight hd positive tau split small initial *
      density (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial))
    (chart output).1 (chart output).2
  rw [chart.symm_apply_apply] at frozen
  refine frozen.trans ?_
  unfold markedActualNativeRetainedOperator
  rw [nativeChart_read, ← canonicalProductCoordinates_fst]
  apply tsum_congr
  intro initial
  dsimp only
  erw [retainedLocalSignedWeight_product hd positive tau split small initial.1 (chart output).2]
  apply congrArg (fun native => retainedNativePenroseWeight hd positive tau split small initial.1 * density native)
  apply (nativeChart split small roots).injective
  rw [nativeChart_read, MeasurableEquiv.apply_symm_apply]
  exact (canonicalProductCoordinates_fst (original split) (retainedCanonical_labelBounds split)
    (chart.symm (initial.1, (chart output).2))).symm.trans
      (congrArg Prod.fst (chart.apply_symm_apply _))

/-- The existing retained native contraction gives genuine joint L1 of the
same operator in marked coordinates. Only an input L1 premise remains. -/
theorem integrable_markedActualNativeRetainedOperator
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (density : Configuration d (whole split small).molecule.data.incidence.lineCount → ℝ)
    (inputL1 : Integrable density) :
    Integrable (markedActualNativeRetainedOperator split small roots hd positive tau density) := by
  have movedInput := ((nativeChart_preserving (d := d) split small roots).symm
    (nativeChart split small roots)).integrable_comp_of_integrable inputL1
  have originalL1 := (retainedNativeOperator_L1_bound hd positive tau split small f0 finite
    (fun initial => density ((nativeChart split small roots).symm initial)) movedInput).1
  exact (nativeChart_preserving split small roots).integrable_comp_of_integrable originalL1

/-- The actual previous correlation's induction expansion passes through
this SAME complete signed retained operator. Every original marked subset
and the propagated previous residual remain, with no operator identity
assumed as an input. This is the regular input step for the E_H recurrence. -/
theorem ae_actualNativeRetainedCorrelation_markedInput
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (factor : PhasePoint d → ℝ)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (residual : Configuration d (retained split small).1.data.incidence.lineCount → ℝ)
    (expansion : ∀ᵐ initial : Configuration d (retained split small).1.data.incidence.lineCount ∂volume,
      Section4ActualAE.actualSignedCorrelation epsilon
        (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (retained split small).1.data.incidence.lineCount initial =
      (∑ H : {H : Finset ℕ // H ∈ (retained split small).1.labels.labelSet.powerset},
        definition514MarkedEquation542Input d
          (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) factor (previous H.1) initial) +
        residual initial) :
    ∀ᵐ output : Configuration d (retained split small).1.data.incidence.lineCount ∂volume,
      markedActualNativeRetainedOperator split small roots hd positive tau
        (Section4ActualAE.actualSignedCorrelation epsilon
          (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
          (retained split small).1.data.incidence.lineCount) output =
      (∑ H : {H : Finset ℕ // H ∈ (retained split small).1.labels.labelSet.powerset},
        markedActualNativeRetainedOperator split small roots hd positive tau
          (definition514MarkedEquation542Input d
            (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) factor (previous H.1)) output) +
        markedActualNativeRetainedOperator split small roots hd positive tau residual output := by
  let Parts := {H : Finset ℕ // H ∈ (retained split small).1.labels.labelSet.powerset}
  let P := nativeChart (d := d) split small roots
  let flow := fun initial => geometricTrajectory (retainedCanonicalDeletion split)
    Identity.equivFin hd positive tau initial tau.1
  let correlation := Section4ActualAE.actualSignedCorrelation epsilon
    (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
    (retained split small).1.data.incidence.lineCount
  let input := fun H : Parts => definition514MarkedEquation542Input d
    (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) factor (previous H.1)
  let good := fun initial => correlation (P.symm initial) =
    (∑ H : Parts, input H (P.symm initial)) + residual (P.symm initial)
  have moved : ∀ᵐ initial ∂volume, good initial :=
    ((nativeChart_preserving (d := d) split small roots).symm P).quasiMeasurePreserving.ae expansion
  have null : volume (flow '' {initial | ¬ good initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (retainedCanonicalDeletion split) Identity.equivFin tau) tau.1 (ae_iff.mp moved)
  have avoids := (nativeChart_preserving (d := d) split small roots).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp null)
  filter_upwards [avoids] with output outside
  have finiteFiber : {initial | flow initial = P output}.Finite :=
    finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning (retainedCanonicalDeletion split) Identity.equivFin tau) tau.1 (P output)
  letI : Fintype {initial // flow initial = P output} := finiteFiber.fintype
  change (∑' initial : {initial // flow initial = P output},
      retainedNativePenroseWeight hd positive tau split small initial.1 * correlation (P.symm initial.1)) =
    (∑ H : Parts, ∑' initial : {initial // flow initial = P output},
      retainedNativePenroseWeight hd positive tau split small initial.1 * input H (P.symm initial.1)) +
    ∑' initial : {initial // flow initial = P output},
      retainedNativePenroseWeight hd positive tau split small initial.1 * residual (P.symm initial.1)
  simp_rw [tsum_fintype]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro initial _
  have valid : good initial.1 := by
    by_contra bad
    exact outside ⟨initial.1, bad, initial.2⟩
  change correlation (P.symm initial.1) = _ at valid
  rw [valid, mul_add, Finset.mul_sum]

variable (Hprev : Finset ℕ) (previous : Hprev ⊆ (retained split small).1.labels.labelSet)
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)

/-- The actual marked-input product on native output measure. A good
complement is selected only after Fubini; no prescribed null slice is used.
The output conull set precedes every factor and coherent previous cumulant. -/
theorem ae_markedActualNativeRetainedInput_eq_componentProduct :
    ∀ᵐ output : Configuration d (whole split small).molecule.data.incidence.lineCount ∂volume,
      ∀ (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d),
        markedActualNativeRetainedOperator split small roots hd positive tau
          (definition514MarkedEquation542Input d (markedActualInputMolecule split small Hprev previous) fA
            (cumulant.coherent.value Hprev)) output =
        ∏ part : Part split small Hprev,
          markedActualNativeLocalOperator split small Hprev roots hd positive tau part
            (definition514CanonicalMarkedComponentEquation542Input d
              (markedActualInputMolecule split small Hprev previous) fA cumulant part)
            (definition514ComponentConfigurationAt (retained split small) Hprev d Identity.equivFin part Identity.equivFin output) := by
  let chart := canonicalProductCoordinates (whole split small) (markedActualRootedBounds split small roots) d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N (whole split small).molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  haveI : SigmaFinite (volume : Measure (Configuration d (whole split small).molecule.data.incidence.lineCount)) :=
    Measure.pi.sigmaFinite _
  have physical : ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d),
        markedActualNativeRetainedOperator split small roots hd positive tau
          (definition514MarkedEquation542Input d (markedActualInputMolecule split small Hprev previous) fA
            (cumulant.coherent.value Hprev))
          (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output) =
        ∏ part : Part split small Hprev,
          markedActualNativeLocalOperator split small Hprev roots hd positive tau part
            (definition514CanonicalMarkedComponentEquation542Input d
              (markedActualInputMolecule split small Hprev previous) fA cumulant part)
            (definition514ComponentConfigurationAt (retained split small) Hprev d Identity.equivFin part Identity.equivFin
              (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output)) := by
    filter_upwards [ae_sourceRetainedOperator_native_read split small roots hd positive tau,
      ae_sourceRetained_markedInput_eq_componentProduct split small Hprev roots hd positive tau previous]
      with output read product
    intro fA cumulant
    refine (read _).symm.trans ((product fA cumulant).trans ?_)
    apply Finset.prod_congr rfl
    intro part _
    rw [markedActualLocalInput_eq_componentRead split small Hprev roots part output]
  have pulled := ((canonicalProductCoordinates_measurePreserving (whole split small)
    (markedActualRootedBounds split small roots) d).symm chart).quasiMeasurePreserving.ae physical
  filter_upwards [Measure.ae_ae_of_ae_prod pulled] with native good
  obtain ⟨frozen, equal⟩ := good.exists
  have read : canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots)
      (chart.symm (native, frozen)) = native :=
    (canonicalProductCoordinates_fst (whole split small) (markedActualRootedBounds split small roots)
      (chart.symm (native, frozen))).symm.trans (congrArg Prod.fst (chart.apply_symm_apply _))
  simpa only [read] using equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
