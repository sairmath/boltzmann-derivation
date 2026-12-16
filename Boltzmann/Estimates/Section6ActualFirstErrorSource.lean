module

public import Boltzmann.Estimates.Section6ActualFirstErrorIntegralSum
public import Boltzmann.HardSphere.Proposition75InitialGainGeometricPlusIntegral

/-!
# The actual first error reaches its original approved PLUS image

The existing actual-family PAPER expansion and coefficient-one source
image are reused. On each original bounded-error representative, the
published Proposition 7.5 bounds its whole geometric root mass by the
same approved PLUS functional. The original root charts, physical layer
width, all initial links, epsilon factor and one isolated gain remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstErrorSource
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5InitialGainErrorSource Section5InitialGainErrorHistoryIntegral
open Section5InitialGainErrorHistoryCoordinates Section5InitialGainErrorHistoryInput
open Section5InitialGainRecursiveSource Section5FullSourcePaperHistory
open Section5InitialGainGeometricMajorant
open Proposition75InitialGainGeometricPlusIntegral
open Section15StructuralEngine
open Section5ActualMeasurableLayerApproximation Section5ActualConstructedErrorFamily
open Section6ActualFirstErrorIntegralSum
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}

private abbrev sourceTerminal
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  (fullErrorRetainedOneLayer (identityRetained cls)).molecule

private def sourceRootChart
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    Configuration d s ≃ᵐ MoleculeRootConfiguration d (sourceTerminal cls).data :=
  let roots := (fullErrorRetainedRepresentative_conditions (identityRetained cls)).1.1.1.2.2.1
  let index := (remark513RootLineEquivPaperParticleLabel (sourceTerminal cls) s roots).trans
    (paperParticleLabelEquivFin s)
  MeasurableEquiv.piCongrLeft
    (fun _ : RootLine (sourceTerminal cls).data.layers => PhasePoint d) index.symm

private theorem sourceRootChart_preserving
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    MeasurePreserving (sourceRootChart (d := d) cls) volume volume := by
  exact volume_measurePreserving_piCongrLeft _ _

private theorem sourceRootChart_read
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s))
    (head : Configuration d s) :
    sourceRootChart cls head =
      remark513PaperConfigurationToMoleculeRoot (sourceTerminal cls) s
        (fullErrorRetainedRepresentative_conditions (identityRetained cls)).1.1.1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
  let roots := (fullErrorRetainedRepresentative_conditions (identityRetained cls)).1.1.1.2.2.1
  let index := (remark513RootLineEquivPaperParticleLabel (sourceTerminal cls) s roots).trans
    (paperParticleLabelEquivFin s)
  funext line
  have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
    (β := fun _ : RootLine (sourceTerminal cls).data.layers => PhasePoint d) head (index line)
  rw [Equiv.symm_apply_apply] at coordinate
  change MeasurableEquiv.piCongrLeft
    (fun _ : RootLine (sourceTerminal cls).data.layers => PhasePoint d) index.symm head line = _
  rw [coordinate]
  rw [remark513PaperConfigurationToMoleculeRoot_apply,
    paperConfigurationMeasurableEquiv_symm_apply]
  rfl

variable (later : 2 ≤ ell.1) (hd : 2 ≤ d)
  (compatible : parameters.DimensionCompatible d) (rootCap : s ≤ parameters.A ell.1)
  {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)

/-- The exact source in the actual first-error sum reaches its own full
approved PLUS, with its original epsilon, layer width, Q and single gain.
The output is its existing bounded-error representative, not an FTrc
replacement or a new choice of physical coordinates. -/
private theorem actualFirstErrorSourceWhole_lintegral_le_fullPLUS
    (source : Source (s := s) later) :
    let representative := identitySourceTargetRepresentative later hd compatible rootCap source
    let M := representative.1
    let lowest : M.molecule.data.layers.bounds.ellLo = 1 := representative.2.1.1.1
    (∫⁻ head : Configuration d s,
      errorSourceWholeGeometricMajorant later (identityRetained source.1) source.2.1.1
        (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 source.2.2.2 hd positive tau fA
        (fun _ => convention)
        (remark513PaperConfigurationToMoleculeRoot (sourceTerminal source.1) s
          (fullErrorRetainedRepresentative_conditions (identityRetained source.1)).1.1.1.2.2.1
          ((paperConfigurationMeasurableEquiv d s).symm head))) ≤
      ENNReal.ofReal (epsilon ^ (s * (d - 1))) * ENNReal.ofReal (M.gain.factor d epsilon) *
        M.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
          representative.2.2.1 M.molecule.wellFormed.linePathWellFormed
          M.molecule.wellFormed.definition73AtomBranchPresentationFamily epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput representative.2.2.1 lowest.symm.le Identity.equivFin
              tau fA (AdmissibleInitialLinkFactor.ofBoundary M.molecule.wellFormed Identity.equivFin epsilon
                (errorSourceInitialBoundary later (identityRetained source.1) source.2.1.1
                  (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 (fun _ => convention)))) input)) := by
  dsimp only
  let representative := identitySourceTargetRepresentative later hd compatible rootCap source
  let M := representative.1
  let S := errorSourceSequence later (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) source.2.2.1
  let deleted := section5FullSourceWholeDeletion S
    (errorSourceSequence_isFull later (identityRetained source.1) source.2.1.1
      (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 source.2.2.2)
  let boundary := errorSourceInitialBoundary later (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 (fun _ => convention)
  have lowest : M.molecule.data.layers.bounds.ellLo = 1 := representative.2.1.1.1
  let chart : Configuration d s ≃ᵐ MoleculeRootConfiguration d M.molecule.data :=
    (sourceRootChart source.1).trans
      (rootChart later (identityRetained source.1) source.2.1.1
        (Finset.mem_powerset.mp source.2.1.2) source.2.2.1)
  have chartPreserving : MeasurePreserving chart volume volume :=
    (rootChart_preserving (d := d) later (identityRetained source.1) source.2.1.1
      (Finset.mem_powerset.mp source.2.1.2) source.2.2.1).comp
        (sourceRootChart_preserving source.1)
  have massRead :
      (∫⁻ head : Configuration d s,
        errorSourceWholeGeometricMajorant later (identityRetained source.1) source.2.1.1
          (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 source.2.2.2 hd positive tau fA
          (fun _ => convention)
          (remark513PaperConfigurationToMoleculeRoot (sourceTerminal source.1) s
            (fullErrorRetainedRepresentative_conditions (identityRetained source.1)).1.1.1.2.2.1
            ((paperConfigurationMeasurableEquiv d s).symm head))) =
        ∫⁻ root : MoleculeRootConfiguration d M.molecule.data,
          initialGainGeometricUnsignedIntegral M.gain deleted Identity.equivFin lowest.symm.le
            hd positive tau fA boundary root := by
    calc
      _ = ∫⁻ head : Configuration d s,
          initialGainGeometricUnsignedIntegral M.gain deleted Identity.equivFin lowest.symm.le
            hd positive tau fA boundary (chart head) := by
        apply lintegral_congr
        intro head
        rw [← sourceRootChart_read source.1 head]
        rfl
      _ = _ := chartPreserving.lintegral_comp_emb chart.measurableEmbedding _
  have rootCount : Fintype.card (RootLine M.molecule.data.layers) = s :=
    (fintypeCard_rootLine M.molecule.data.layers).trans
      (rootLineNumber_eq_of_rootLabelSet_eq_Icc M.molecule s representative.2.2.2)
  have exponentRead : (((d - 1 : ℕ) : ℤ) * (Fintype.card (RootLine M.molecule.data.layers) : ℤ)) =
      ((s * (d - 1) : ℕ) : ℤ) := by
    rw [rootCount, Nat.cast_mul]
    ring
  have bound := proposition75_initialGainGeometricUnsignedIntegral_lintegral_le_fullPLUS
    M.molecule.wellFormed representative.2.2.1 lowest M.gain deleted Identity.equivFin
    hd positive tau fA boundary
  rw [exponentRead, zpow_natCast] at bound
  exact massRead.trans_le bound

private def imageSource
    (target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap)) : Source (s := s) later :=
  Classical.choose (Finset.mem_image.mp target.2)

/-- The existing finite-image representative's full approved PLUS. Its
single original isolated gain is included; the root epsilon factor stays
outside, as in the actual first-error consumer and Proposition 6.3. -/
def actualFirstErrorImageFullPLUS
    (later : 2 ≤ ell.1) (hd : 2 ≤ d)
    (compatible : parameters.DimensionCompatible d) (rootCap : s ≤ parameters.A ell.1)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap)) : ℝ≥0∞ :=
  let representative := errorSourceImageRepresentative later hd compatible rootCap target
  let M := representative.1
  let lowest : M.molecule.data.layers.bounds.ellLo = 1 := representative.2.1.1.1
  ENNReal.ofReal (M.gain.factor d parameters.epsilon) *
    M.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      representative.2.2.1 M.molecule.wellFormed.linePathWellFormed
      M.molecule.wellFormed.definition73AtomBranchPresentationFamily parameters.epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput representative.2.2.1 lowest.symm.le Identity.equivFin
          parameters.tau fA (AdmissibleInitialLinkFactor.ofBoundary M.molecule.wellFormed Identity.equivFin
            parameters.epsilon (fun _ => convention))) input))

/-- The exact finite-image whole majorant already used by the actual
first-error integral sum reaches its own approved PLUS. No PAPER/geometry
comparison is reversed, and every original parameter is retained. -/
theorem actualFirstError_imageWhole_lintegral_le_fullPLUS
    (later : 2 ≤ ell.1) (hd : 2 ≤ d)
    (compatible : parameters.DimensionCompatible d) (rootCap : s ≤ parameters.A ell.1)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap)) :
    (∫⁻ head : Configuration d s,
      errorSourceImageWholeGeometricMajorant later hd compatible rootCap
        parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention) target head) ≤
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        actualFirstErrorImageFullPLUS later hd compatible rootCap fA convention target := by
  let source := imageSource later hd compatible rootCap target
  have bound := actualFirstErrorSourceWhole_lintegral_le_fullPLUS later hd compatible rootCap
    parameters.epsilon_positive parameters.tau fA convention source
  change (∫⁻ head : Configuration d s,
    errorSourceWholeGeometricMajorant later (identityRetained source.1) source.2.1.1
      (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 source.2.2.2 hd
      parameters.epsilon_positive parameters.tau fA (fun _ => convention)
      (remark513PaperConfigurationToMoleculeRoot (sourceTerminal source.1) s
        (fullErrorRetainedRepresentative_conditions (identityRetained source.1)).1.1.1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head))) ≤ _
  exact bound.trans_eq (mul_assoc _ _ _)


/-- The actual later first error is bounded by the approved PLUS on
precisely its original finite source image. The original source expansion,
all root coordinates and the coefficient-one image sum are the existing
actual-family consumer; Proposition 7.5 supplies the same-Q integral leaf.
The isolated initial gain is retained once in each image term. -/
theorem exists_pos_actualConstructedFirstErrorFamily_later_lintegral_le_fullPLUSImageSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        (compatible : parameters.DimensionCompatible d) → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L) (later : 2 ≤ ell.1)
            (s : ℕ) (rootCap : s ≤ parameters.A ell.1),
            let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head|) ≤
              ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
                ∑ target : ↥(identitySourceTargetImage later hd compatible rootCap),
                  actualFirstErrorImageFullPLUS later hd compatible rootCap fA convention target := by
  obtain ⟨epsilon0, positive0, original⟩ :=
    exists_pos_actualConstructedFirstErrorFamily_later_lintegral_le_imageWholeIntegralSum_fixedScales
      d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial convention ell later s rootCap
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  have samePaper := original parameters compatible sameL small two f0 finite spatial
    convention ell later s rootCap
  have each := Finset.sum_le_sum (s := Finset.univ)
    (fun target _ => actualFirstError_imageWhole_lintegral_le_fullPLUS
      later hd compatible rootCap fA convention target)
  exact samePaper.trans (each.trans_eq (Finset.mul_sum _ _ _).symm)

end
end Boltzmann.Estimates.Section6ActualFirstErrorSource
