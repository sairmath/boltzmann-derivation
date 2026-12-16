module

public import Boltzmann.HardSphere.Section5MarkedPaperHistoryKernel
public import Boltzmann.HardSphere.Section5NativePaperGeometricMajorant
public import Boltzmann.HardSphere.Section5ActualCorrelationMarkedInput
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# History integration in the original marked paper step

The actual weighted kernel is expressed on the literal Q roots and original
nonroot lines, including the original epsilon factor. Its joint L1 and the
AE recursive interchange follow from the proved native history kernel and
the existing volume-preserving root/nonroot chart. No conditional-integral
or joint-output-integrability premise is added.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} {parameters : Definition57Parameters} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot parameters ell Q)
  (deleted : AllODeletedCMolecule marked.molecule.1.data)
  (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Literal original marked paper integrand, with its complete chronological
weight, source input, Q root reader, nonroot carrier and epsilon factor. -/
def markedPaperStepKernel (fA : PhasePoint d → ℝ)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    (root : Definition514RootLabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) : ℝ :=
  associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
    phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
      (fun initial => canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds
        hd positive parameters.Lambda parameters.Gamma tau
        (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
          marked.molecule.2.1.2.2.2.2.2) initial *
        definition514MarkedEquation542Input d marked fA prior initial)
      (assembleMoleculeConfiguration Identity.equivFin
        (definition514RootConfigurationOfLabels d marked root, nonroot))

private def rootChart : Definition514RootLabelConfiguration d Q ≃ᵐ
    MoleculeRootConfiguration d marked.molecule.1.data :=
  MeasurableEquiv.piCongrLeft (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d)
    ((LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).trans
      (Equiv.subtypeEquivRight (fun label => by
        rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]))).symm

private theorem rootChart_read (root : Definition514RootLabelConfiguration d Q) :
    rootChart marked root = definition514RootConfigurationOfLabels d marked root := by
  let names := (LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).trans
    (Equiv.subtypeEquivRight (fun label => by
      rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]))
  funext line
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) names.symm root (names line)
  rw [Equiv.symm_apply_apply] at read
  exact read

private theorem rootChart_preserving : MeasurePreserving (rootChart (d := d) marked) :=
  volume_measurePreserving_piCongrLeft _ _

private def markedSplit : Configuration d marked.molecule.1.data.incidence.lineCount ≃ᵐ
    Definition514RootLabelConfiguration d Q × MoleculeNonrootConfiguration d marked.molecule.1.data :=
  (moleculeConfigurationSplitMeasurableEquiv d marked.molecule.1.data Identity.equivFin).trans
    ((rootChart marked).symm.prodCongr (MeasurableEquiv.refl _))

private theorem markedSplit_preserving : MeasurePreserving (markedSplit (d := d) marked)
    (volume : Measure (Configuration d marked.molecule.1.data.incidence.lineCount))
    ((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
      (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data))) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  exact (((rootChart_preserving marked).symm (rootChart marked)).prod (MeasurePreserving.id _)).comp
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d marked.molecule.1.data Identity.equivFin)

private theorem markedSplit_symm (root : Definition514RootLabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) :
    (markedSplit marked).symm (root, nonroot) = assembleMoleculeConfiguration Identity.equivFin
      (definition514RootConfigurationOfLabels d marked root, nonroot) := by
  change assembleMoleculeConfiguration Identity.equivFin (rootChart marked root, nonroot) = _
  rw [rootChart_read]

variable {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
  (capPositive : 1 ≤ parameters.Lambda)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
  (prior : Definition514MarkedLabelConfiguration d marked × R → ℝ) (priorL1 : Integrable prior)

include capPositive f0 finite factorL1 priorL1

/-- Joint integrability in the original Q root, nonroot and history variables
is produced by the actual weighted dynamics, from joint prior L1 alone. -/
theorem integrable_markedPaperStepHistoryKernel :
    Integrable (fun output : Definition514RootLabelConfiguration d Q ×
        (MoleculeNonrootConfiguration d marked.molecule.1.data × R) =>
      markedPaperStepKernel marked deleted bounds hd positive tau fA
        (fun root => prior (root, output.2.2)) output.1 output.2.1)
      ((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
        ((volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)).prod volume)) := by
  haveI : SigmaFinite (volume : Measure (Definition514RootLabelConfiguration d Q)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  let chart := ((markedSplit (d := d) marked).prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc
  have preserving : MeasurePreserving chart
      ((volume : Measure (Configuration d marked.molecule.1.data.incidence.lineCount)).prod volume)
      ((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
        ((volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)).prod volume)) :=
    volume_preserving_prodAssoc.comp ((markedSplit_preserving marked).prod (MeasurePreserving.id _))
  have nativeL1 := integrable_markedPaperHistoryKernel marked deleted bounds hd positive capPositive tau
    f0 finite fA factorL1 prior priorL1
  have joint := ((preserving.symm chart).integrable_comp_of_integrable nativeL1).const_mul
    (associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon)
  refine joint.congr (Filter.Eventually.of_forall fun output => ?_)
  have inverseRead : chart.symm output =
      ((markedSplit marked).symm (output.1, output.2.1), output.2.2) := rfl
  dsimp only [Function.comp_def]
  rw [inverseRead]
  dsimp only
  rw [markedSplit_symm]
  rfl

/-- The actual original marked step with an integrated prior equals the
joint nonroot/history integral at AE literal Q roots. Integrability of the
joint kernel is supplied above, not assumed at the selected root. -/
theorem ae_markedPaperStep_historyIntegral :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      Integrable (fun paired : MoleculeNonrootConfiguration d marked.molecule.1.data × R =>
        markedPaperStepKernel marked deleted bounds hd positive tau fA
          (fun previous => prior (previous, paired.2)) root paired.1) ∧
      (∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau fA
        (fun previous => ∫ history : R, prior (previous, history)) root nonroot) =
      ∫ paired : MoleculeNonrootConfiguration d marked.molecule.1.data × R,
        markedPaperStepKernel marked deleted bounds hd positive tau fA
          (fun previous => prior (previous, paired.2)) root paired.1 := by
  haveI : SigmaFinite (volume : Measure (Definition514RootLabelConfiguration d Q)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  have native := ae_markedPaperOperator_historyIntegral marked deleted bounds hd positive capPositive tau
    f0 finite fA factorL1 prior priorL1
  have good := Measure.ae_ae_of_ae_prod
    (((markedSplit_preserving (d := d) marked).symm (markedSplit marked)).quasiMeasurePreserving.ae native)
  have joint := integrable_markedPaperStepHistoryKernel marked deleted bounds hd positive tau capPositive
    f0 finite fA factorL1 prior priorL1
  filter_upwards [joint.prod_right_ae, good] with root sectionL1 sectionEq
  refine ⟨sectionL1, ?_⟩
  calc
    _ = ∫ nonroot, ∫ history : R, markedPaperStepKernel marked deleted bounds hd positive tau fA
        (fun previous => prior (previous, history)) root nonroot := by
      apply integral_congr_ae
      filter_upwards [sectionEq] with nonroot equal
      rw [markedSplit_symm] at equal
      change associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon * _ =
        ∫ history : R, associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon * _
      rw [equal.2, integral_const_mul]
    _ = _ := integral_integral sectionL1

/-- The integrated original marked paper step is bounded by the positive
joint integral of its SAME geometric source operator. All history variables,
literal Q roots, nonroot volumes and epsilon factors remain unchanged; the
geometric positive integral is allowed to be infinite. -/
theorem ae_markedPaperStep_history_geometric_majorant
    (factorNonnegative : ∀ point, 0 ≤ fA point)
    (priorNonnegative : ∀ input, 0 ≤ prior input) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      ENNReal.ofReal (∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau fA
        (fun previous => ∫ history : R, prior (previous, history)) root nonroot) ≤
      ∫⁻ paired : MoleculeNonrootConfiguration d marked.molecule.1.data × R,
        ENNReal.ofReal (associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
          Definition322323GeometricDynamicsIntegral.geometricUnsignedOperator deleted Identity.equivFin hd positive tau
            (definition514MarkedEquation542Input d marked fA (fun previous => prior (previous, paired.2)))
            (assembleMoleculeConfiguration Identity.equivFin
              (definition514RootConfigurationOfLabels d marked root, paired.1))) := by
  haveI : SigmaFinite (volume : Measure (Definition514RootLabelConfiguration d Q)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  have operators := ae_canonicalNativePaperOperator_geometric_bounds
    (definition514MarkedOneLayerMolecule marked) deleted bounds marked.molecule.2.1.2.2.2.2.1 hd positive tau
    (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
      marked.molecule.2.1.2.2.2.2.2)
  have sections := Measure.ae_ae_of_ae_prod
    (((markedSplit_preserving (d := d) marked).symm (markedSplit marked)).quasiMeasurePreserving.ae operators)
  have interchange := ae_markedPaperStep_historyIntegral marked deleted bounds hd positive tau capPositive
    f0 finite fA factorL1 prior priorL1
  filter_upwards [interchange, sections] with root integrate bounded
  let weighted := fun paired : MoleculeNonrootConfiguration d marked.molecule.1.data × R =>
    markedPaperStepKernel marked deleted bounds hd positive tau fA
      (fun previous => prior (previous, paired.2)) root paired.1
  let geometric := fun paired : MoleculeNonrootConfiguration d marked.molecule.1.data × R =>
    associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
      Definition322323GeometricDynamicsIntegral.geometricUnsignedOperator deleted Identity.equivFin hd positive tau
        (definition514MarkedEquation542Input d marked fA (fun previous => prior (previous, paired.2)))
        (assembleMoleculeConfiguration Identity.equivFin (definition514RootConfigurationOfLabels d marked root, paired.1))
  have compared : ∀ᵐ paired ∂(volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data × R)),
      0 ≤ weighted paired ∧ weighted paired ≤ geometric paired := by
    have lifted := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)))
      (ν := (volume : Measure R))).ae bounded
    filter_upwards [lifted] with paired bound
    rw [markedSplit_symm] at bound
    have inputNonnegative (initial : Configuration d marked.molecule.1.data.incidence.lineCount) :
        0 ≤ definition514MarkedEquation542Input d marked fA (fun previous => prior (previous, paired.2)) initial := by
      apply mul_nonneg _ (priorNonnegative _)
      apply Finset.prod_nonneg
      intro line _
      split_ifs
      · exact zero_le_one
      · exact factorNonnegative _
    have law := bound _ inputNonnegative
    have prefactor := (associatedIntegralEpsilonFactor_pos (data := marked.molecule.1.data) (d := d) positive).le
    exact ⟨mul_nonneg prefactor law.1, mul_le_mul_of_nonneg_left law.2 prefactor⟩
  rw [integrate.2, ofReal_integral_eq_lintegral_ofReal integrate.1 (compared.mono (fun _ law => law.1))]
  exact lintegral_mono_ae (compared.mono (fun _ law => ENNReal.ofReal_le_ofReal law.2))

omit capPositive f0 finite factorL1 priorL1 in
/-- Equality almost everywhere of the entire previous-H input propagates
through the SAME weighted original marked step. The conull Q-root set
precedes all birth factors; no pointwise representative or integrability
premise is imposed on either prior. -/
theorem ae_markedPaperStep_prior_congr
    (first second : Definition514MarkedLabelConfiguration d marked → ℝ)
    (same : first =ᵐ[volume] second) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      ∀ factor : PhasePoint d → ℝ,
      (∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor first root nonroot) =
        ∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor second root nonroot := by
  let names := definition514MarkedLabelIndexEquiv marked
  let rename := MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d) names.symm
  have renameMP : MeasurePreserving rename volume volume := volume_measurePreserving_piCongrLeft _ names.symm
  have projected := (Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_definition514MarkedSplit (d := d) marked).quasiMeasurePreserving).ae
      (renameMP.quasiMeasurePreserving.ae same)
  have priors : ∀ᵐ initial : Configuration d marked.molecule.1.data.incidence.lineCount ∂volume,
      first (definition514MarkedLabelConfigurationOfFull d marked initial) =
        second (definition514MarkedLabelConfigurationOfFull d marked initial) := by
    filter_upwards [projected] with initial equal
    have read : rename (definition514MarkedSplit marked initial).1 =
        definition514MarkedLabelConfigurationOfFull d marked initial := by
      funext label
      have atLabel := MeasurableEquiv.piCongrLeft_apply_apply names.symm
        (β := fun _ => PhasePoint d) (definition514MarkedSplit marked initial).1 (names label)
      rw [Equiv.symm_apply_apply] at atLabel
      exact atLabel
    simpa only [Function.comp_def, read] using equal
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  have null : volume (flow '' {initial | first (definition514MarkedLabelConfigurationOfFull d marked initial) ≠
      second (definition514MarkedLabelConfigurationOfFull d marked initial)}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive (allOGeometricGoverning deleted Identity.equivFin tau)
      tau.1 (ae_iff.mp priors)
  have native : ∀ᵐ output : Configuration d marked.molecule.1.data.incidence.lineCount ∂volume,
      ∀ factor : PhasePoint d → ℝ,
      phaseFiberSumReal flow (fun initial =>
        canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds hd positive
          parameters.Lambda parameters.Gamma tau
          (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
            marked.molecule.2.1.2.2.2.2.2) initial * definition514MarkedEquation542Input d marked factor first initial) output =
      phaseFiberSumReal flow (fun initial =>
        canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds hd positive
          parameters.Lambda parameters.Gamma tau
          (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
            marked.molecule.2.1.2.2.2.2.2) initial * definition514MarkedEquation542Input d marked factor second initial) output := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with output outside
    intro factor
    apply tsum_congr
    intro initial
    have equal : first (definition514MarkedLabelConfigurationOfFull d marked initial.1) =
        second (definition514MarkedLabelConfigurationOfFull d marked initial.1) := by
      by_contra different
      exact outside ⟨initial.1, different, initial.2⟩
    simp only [definition514MarkedEquation542Input, equal]
  haveI : SigmaFinite (volume : Measure (Definition514RootLabelConfiguration d Q)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  have sections := Measure.ae_ae_of_ae_prod
    (((markedSplit_preserving (d := d) marked).symm (markedSplit marked)).quasiMeasurePreserving.ae native)
  filter_upwards [sections] with root good
  intro factor
  apply integral_congr_ae
  filter_upwards [good] with nonroot equal
  rw [markedSplit_symm] at equal
  exact congrArg (fun value => associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon * value) (equal factor)

omit priorL1 in
/-- The original marked paper integrand is jointly integrable in its Q
roots and nonroots for an ordinary L1 prior. This is the initial input to
the history-kernel induction, using the existing native L1 producer. -/
theorem integrable_markedPaperStepKernel
    (previous : Definition514MarkedLabelConfiguration d marked → ℝ)
    (previousL1 : Integrable previous) :
    Integrable (fun output : Definition514RootLabelConfiguration d Q ×
        MoleculeNonrootConfiguration d marked.molecule.1.data =>
      markedPaperStepKernel marked deleted bounds hd positive tau fA previous output.1 output.2)
      ((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
        (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data))) := by
  have native := (canonicalNativePaperOperator_L1_bound (definition514MarkedOneLayerMolecule marked)
    deleted bounds marked.molecule.2.1.2.2.2.2.1 hd positive capPositive tau
    (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
      marked.molecule.2.1.2.2.2.2.2) f0 finite
    (definition514MarkedEquation542Input d marked fA previous)
    (definition514MarkedEquation542Input_integrable marked factorL1 previousL1)).1
  have joint := (((markedSplit_preserving (d := d) marked).symm (markedSplit marked)).integrable_comp_of_integrable native).const_mul
    (associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon)
  refine joint.congr (Filter.Eventually.of_forall fun output => ?_)
  rcases output with ⟨root, nonroot⟩
  dsimp only [Function.comp_def]
  rw [markedSplit_symm]
  rfl


omit priorL1 in
/-- The actual previous correlation with the full induction hypothesis
(5.40), including its residual, is bounded at AE literal Q roots by all
original marked paper steps and the propagated original residual. Joint L1
is derived from the supplied previous-layer inputs. The original O index
on the left is compared by actual physical covariance, never identified by
choice or replaced by an unweighted operator. -/
theorem ae_actualCorrelation_markedStep_majorant
    (index : Definition57ExactPaperOAtomIndexing (definition514MarkedOneLayerMolecule marked))
    (caps : ℕ → ℕ) (L : ℕ)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (previousL1 : ∀ H ⊆ marked.molecule.1.labels.labelSet, Integrable (previous H))
    (residual : Configuration d marked.molecule.1.data.incidence.lineCount → ℝ)
    (residualL1 : Integrable residual)
    (expansion : ∀ᵐ initial : Configuration d marked.molecule.1.data.incidence.lineCount ∂volume,
      Section4ActualAE.actualSignedCorrelation epsilon
        (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        marked.molecule.1.data.incidence.lineCount initial =
        (∑ H : {H : Finset ℕ // H ∈ marked.molecule.1.labels.labelSet.powerset},
          definition514MarkedEquation542Input d
            { molecule := marked.molecule, previousLabels := H.1, previousLabels_subset := Finset.mem_powerset.mp H.2 }
            fA (previous H.1) initial) + residual initial) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
      let weight := canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds hd positive
        parameters.Lambda parameters.Gamma tau index
      let assemble := fun nonroot => assembleMoleculeConfiguration Identity.equivFin
        (definition514RootConfigurationOfLabels d marked root, nonroot)
      (∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
        associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
          phaseFiberSumReal flow (fun initial => weight initial *
            |Section4ActualAE.actualSignedCorrelation epsilon
              (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
              marked.molecule.1.data.incidence.lineCount initial|) (assemble nonroot)) ≤
        (∑ H : {H : Finset ℕ // H ∈ marked.molecule.1.labels.labelSet.powerset},
          ∫ nonroot, markedPaperStepKernel
            { molecule := marked.molecule, previousLabels := H.1, previousLabels_subset := Finset.mem_powerset.mp H.2 }
            deleted bounds hd positive tau (fun point => |fA point|) (fun previousRoot => |previous H.1 previousRoot|)
            root nonroot) +
        ∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
          associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
            phaseFiberSumReal flow (fun initial => weight initial * |residual initial|) (assemble nonroot) := by
  classical
  let Parts := {H : Finset ℕ // H ∈ marked.molecule.1.labels.labelSet.powerset}
  let piece (H : Parts) : Definition514MarkedExactFAtRoot parameters ell Q :=
    { molecule := marked.molecule, previousLabels := H.1, previousLabels_subset := Finset.mem_powerset.mp H.2 }
  let M := definition514MarkedOneLayerMolecule marked
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let weight := canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index
  let operator := fun (rho : Configuration d marked.molecule.1.data.incidence.lineCount → ℝ) => phaseFiberSumReal flow (fun initial => weight initial * rho initial)
  let coefficient := associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon
  let kernel := fun rho (root : Definition514RootLabelConfiguration d Q)
      (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) =>
    coefficient * operator rho (assembleMoleculeConfiguration Identity.equivFin
      (definition514RootConfigurationOfLabels d marked root, nonroot))
  let input := fun H : Parts => definition514MarkedEquation542Input d (piece H) fA (previous H.1)
  let absoluteInput := fun H : Parts => definition514MarkedEquation542Input d (piece H)
    (fun point => |fA point|) (fun previousRoot => |previous H.1 previousRoot|)
  let correlation := Section4ActualAE.actualSignedCorrelation epsilon
    (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
    marked.molecule.1.data.incidence.lineCount
  have inputsL1 (H : Parts) : Integrable (input H) :=
    definition514MarkedEquation542Input_integrable (piece H) factorL1 (previousL1 H.1 (Finset.mem_powerset.mp H.2))
  have absoluteL1 (H : Parts) : Integrable (absoluteInput H) :=
    definition514MarkedEquation542Input_integrable (piece H) factorL1.abs (previousL1 H.1 (Finset.mem_powerset.mp H.2)).abs
  have sumL1 : Integrable (fun initial => (∑ H : Parts, input H initial) + residual initial) :=
    (integrable_finsetSum Finset.univ (fun H _ => inputsL1 H)).add residualL1
  have correlationL1 : Integrable correlation := sumL1.congr (expansion.mono (fun _ equal => equal.symm))
  have kernelL1 (rho : Configuration d marked.molecule.1.data.incidence.lineCount → ℝ) (rhoL1 : Integrable rho) :
      Integrable (fun output : Definition514RootLabelConfiguration d Q × MoleculeNonrootConfiguration d marked.molecule.1.data =>
        kernel rho output.1 output.2)
        ((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
          (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data))) := by
    have native := (canonicalNativePaperOperator_L1_bound M deleted bounds marked.molecule.2.1.2.2.2.2.1
      hd positive capPositive tau index f0 finite rho rhoL1).1
    have pulled := (((markedSplit_preserving (d := d) marked).symm (markedSplit marked)).integrable_comp_of_integrable native).const_mul coefficient
    refine pulled.congr (Filter.Eventually.of_forall fun output => ?_)
    dsimp only [Function.comp_def]
    rw [markedSplit_symm]
    rfl
  have nativeBound := ae_actualNativeCorrelation_markedInput_majorant marked deleted bounds hd positive tau index
    caps L f0 fA previous residual expansion
  have nativeCompare : ∀ᵐ output : Configuration d marked.molecule.1.data.incidence.lineCount ∂volume,
      ∀ rho : Configuration d marked.molecule.1.data.incidence.lineCount → ℝ,
        operator rho output = phaseFiberSumReal flow (fun initial =>
          canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau
            (definition57ExactPaperOAtomIndexing_of_forest M marked.molecule.2.1.2.2.2.2.2) initial * rho initial) output := by
    have covariance := ae_canonicalNativePaperOperator_physical deleted deleted bounds bounds
      (PhysicalLabeledMoleculeIso.refl M.molecule) hd positive parameters.Lambda parameters.Gamma tau index
      (definition57ExactPaperOAtomIndexing_of_forest M marked.molecule.2.1.2.2.2.2.2)
    filter_upwards [covariance] with output equal
    intro rho
    exact equal rho
  have sections := Measure.ae_ae_of_ae_prod
    (((markedSplit_preserving (d := d) marked).symm (markedSplit marked)).quasiMeasurePreserving.ae nativeBound)
  have comparisons := Measure.ae_ae_of_ae_prod
    (((markedSplit_preserving (d := d) marked).symm (markedSplit marked)).quasiMeasurePreserving.ae nativeCompare)
  have markedSections := ae_all_iff.mpr (fun H : Parts => (kernelL1 (absoluteInput H) (absoluteL1 H)).prod_right_ae)
  filter_upwards [(kernelL1 (fun initial => |correlation initial|) correlationL1.abs).prod_right_ae,
    (kernelL1 (fun initial => |residual initial|) residualL1.abs).prod_right_ae,
    markedSections, sections, comparisons] with root actualL1 restL1 eachL1 bounded compared
  have sumSectionL1 : Integrable (fun nonroot => (∑ H : Parts, kernel (absoluteInput H) root nonroot) +
      kernel (fun initial => |residual initial|) root nonroot) :=
    (integrable_finsetSum Finset.univ (fun H _ => eachL1 H)).add restL1
  have estimate : (∫ nonroot, kernel (fun initial => |correlation initial|) root nonroot) ≤
      ∫ nonroot, (∑ H : Parts, kernel (absoluteInput H) root nonroot) +
        kernel (fun initial => |residual initial|) root nonroot := by
    apply integral_mono_ae actualL1 sumSectionL1
    filter_upwards [bounded] with nonroot law
    rw [markedSplit_symm] at law
    have scaled := mul_le_mul_of_nonneg_left law
      (associatedIntegralEpsilonFactor_pos (data := marked.molecule.1.data) (d := d) positive).le
    simpa only [mul_add, Finset.mul_sum] using scaled
  rw [integral_add (integrable_finsetSum Finset.univ (fun H _ => eachL1 H)) restL1,
    integral_finsetSum Finset.univ (fun H _ => eachL1 H)] at estimate
  refine estimate.trans_eq ?_
  apply congrArg (fun value => value + ∫ nonroot, kernel (fun initial => |residual initial|) root nonroot)
  apply Finset.sum_congr rfl
  intro H _
  apply integral_congr_ae
  filter_upwards [compared] with nonroot equal
  rw [markedSplit_symm] at equal
  exact congrArg (fun value => coefficient * value) (equal (absoluteInput H))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
