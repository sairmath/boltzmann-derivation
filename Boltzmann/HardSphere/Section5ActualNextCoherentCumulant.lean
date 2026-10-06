module

public import Boltzmann.HardSphere.Section5ActualSymmetricDensityRepresentative
public import Boltzmann.HardSphere.Section5ActualNextLayerScalars
public import Boltzmann.HardSphere.Section5ActualEmptyMarkedScalar
public import Boltzmann.HardSphere.Definition514Remark517CardinalityCumulant
public import Boltzmann.HardSphere.Section5ActualRawCumulantAESymmetry

/-!
# The normalized representative of the actual next cumulant

Use the existing invariant-null-set representative on the original
canonical raw cumulant, and the already proved Remark-5.17 cardinality
construction. Identification with the original raw values requires the
actual cross-carrier AE law; pointwise symmetry of this construction is
not a substitute for that identification.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
  (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)

private def canonicalRepresentative (n : ℕ) : Definition51FullConfiguration d n → ℝ :=
  if n = 0 then fun _ => 1 else
    symmetricDensityRepresentative
      (actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant (Finset.Icc 1 n))

private theorem canonicalRepresentative_symmetric (n : ℕ)
    (names : Equiv.Perm (Definition46ParticleLabel n)) (z : Definition51FullConfiguration d n) :
    canonicalRepresentative (ell := ell) two hd positive tau fA cumulant n (fun label => z (names label)) =
      canonicalRepresentative (ell := ell) two hd positive tau fA cumulant n z := by
  by_cases empty : n = 0
  · simp only [canonicalRepresentative, ite_eq_left empty]
  · simp only [canonicalRepresentative, ite_eq_right empty]
    exact symmetricDensityRepresentative_symmetric _ names z

private def cardinalValue (n : ℕ) (z : Configuration d n) : ℝ :=
  canonicalRepresentative (ell := ell) two hd positive tau fA cumulant n
    (fun label => z (definition46ParticleLabelEquivFin n label))

private theorem cardinalValue_symmetric (n : ℕ) (sigma : Equiv.Perm (Fin n))
    (z : Configuration d n) :
    cardinalValue (ell := ell) two hd positive tau fA cumulant n z =
      cardinalValue (ell := ell) two hd positive tau fA cumulant n (fun index => z (sigma index)) := by
  let labels := definition46ParticleLabelEquivFin n
  let names := labels.trans (sigma.trans labels.symm)
  have equal := canonicalRepresentative_symmetric (ell := ell) two hd positive tau fA cumulant n
    names (fun label => z (labels label))
  simpa only [cardinalValue, names, Equiv.trans_apply, Equiv.apply_symm_apply, labels] using equal.symm

private def cardinalFamily : Definition514Remark517CardinalityCumulant d where
  value := cardinalValue (ell := ell) two hd positive tau fA cumulant
  symmetric := cardinalValue_symmetric (ell := ell) two hd positive tau fA cumulant
  empty_eq_one := fun _ => by
    simp [cardinalValue, canonicalRepresentative]

/-- The normalized coherent representative built from the unchanged raw
canonical functions. Its AE identification is a separate actual theorem. -/
def actualNextLayerCoherentCumulant : Definition514NormalizedRelabelingCoherentCumulant d :=
  (cardinalFamily (ell := ell) two hd positive tau fA cumulant).toNormalizedCoherent

variable (ellPositive : 1 ≤ ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (factorL1 : Integrable fA) (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))

include ellPositive f0 finite factorL1 previousL1

private theorem canonicalRepresentative_ae_eq (n : ℕ) :
    canonicalRepresentative (ell := ell) two hd positive tau fA cumulant n =ᵐ[volume]
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant (Finset.Icc 1 n) := by
  by_cases empty : n = 0
  · subst n
    have original : actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant ∅ =ᵐ[volume]
        (fun _ => 1) := ae_actualNextLayerRawCumulant_empty_eq_one parameters ellPositive
      two hd positive tau fA cumulant
    have zeroRead : canonicalRepresentative (ell := ell) two hd positive tau fA cumulant 0 =
        (fun _ => 1) := by
      funext z
      simp [canonicalRepresentative]
    rw [zeroRead]
    change (fun _ : Definition514RootLabelConfiguration d (Finset.Icc 1 0) => (1 : ℝ)) =ᵐ[volume]
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant (Finset.Icc 1 0)
    let names := Section5ActualRawCumulantRootNormalization.rootNames (∅ : Finset ℕ)
    let chart := MeasurableEquiv.piCongrLeft
      (fun _ : {label : ℕ // label ∈ (∅ : Finset ℕ)} => PhasePoint d) names.symm
    have preserving : MeasurePreserving chart := volume_measurePreserving_piCongrLeft _ names.symm
    have normalized := Section5ActualRawCumulantRootNormalization.ae_actualNextLayerRawCumulant_root_normalization
      parameters ell two hd positive tau fA cumulant (∅ : Finset ℕ)
    filter_upwards [normalized, preserving.quasiMeasurePreserving.ae original] with z normalization emptyOne
    have chartRead : chart z = fun label => z (names label) := by
      funext label
      change (Equiv.piCongrLeft
        (fun _ : {label : ℕ // label ∈ (∅ : Finset ℕ)} => PhasePoint d) names.symm) z label = _
      simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]
    change actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant ∅ (chart z) = 1 at emptyOne
    rw [chartRead] at emptyOne
    exact (normalization.trans emptyOne).symm
  · rw [canonicalRepresentative, ite_eq_right empty]
    exact symmetricDensityRepresentative_ae_eq _
      (ae_actualNextLayerRawCumulant_Icc_symmetric two hd positive tau fA cumulant
        ellPositive f0 finite factorL1 previousL1 n)

/-- The normalized coherent value is a representative of the unchanged
actual raw cumulant on every literal root carrier, with respect to its
original volume. All symmetry and cross-carrier laws were proved above
from actual class sums; none is an input assumption here. -/
theorem actualNextLayerCoherentCumulant_ae_eq_raw (Q : Finset ℕ) :
    (actualNextLayerCoherentCumulant (ell := ell) two hd positive tau fA cumulant).coherent.value Q =ᵐ[volume]
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant Q := by
  let increasing := Section5ActualRawCumulantRootNormalization.rootNames Q
  let enumerated := Q.equivFin.trans (definition46ParticleLabelEquivFin Q.card).symm
  let permutation := enumerated.symm.trans increasing
  have original := Section5ActualRawCumulantRootNormalization.ae_actualNextLayerRawCumulant_root_normalization
    parameters ell two hd positive tau fA cumulant Q
  have canonical := canonicalRepresentative_ae_eq two hd positive tau fA cumulant
    ellPositive f0 finite factorL1 previousL1 Q.card
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : Definition46ParticleLabel Q.card => PhasePoint d) increasing
  have roots : MeasurePreserving chart := volume_measurePreserving_piCongrLeft _ increasing
  filter_upwards [roots.quasiMeasurePreserving.ae canonical, roots.quasiMeasurePreserving.ae original]
    with z representative normalized
  have chartRead : chart z = fun label => z (increasing.symm label) := by
    funext label
    change (Equiv.piCongrLeft (fun _ : Definition46ParticleLabel Q.card => PhasePoint d)
      increasing) z label = _
    simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  have representativeRead : canonicalRepresentative (ell := ell) two hd positive tau fA cumulant Q.card
      (fun label => z (increasing.symm label)) =
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant (Finset.Icc 1 Q.card)
        (fun label => z (increasing.symm label)) := by
    change canonicalRepresentative (ell := ell) two hd positive tau fA cumulant Q.card (chart z) =
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant (Finset.Icc 1 Q.card)
        (chart z) at representative
    simpa only [chartRead] using representative
  have normalizedRead : actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant
      (Finset.Icc 1 Q.card) (fun label => z (increasing.symm label)) =
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant Q z := by
    change actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant
      (Finset.Icc 1 Q.card) (chart z) =
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant Q
        (fun label => chart z (increasing label)) at normalized
    simpa only [chartRead, Equiv.symm_apply_apply] using normalized
  have invariant := canonicalRepresentative_symmetric (ell := ell) two hd positive tau fA cumulant
    Q.card permutation (fun label => z (increasing.symm label))
  have read : (actualNextLayerCoherentCumulant (ell := ell) two hd positive tau fA cumulant).coherent.value Q z =
      canonicalRepresentative (ell := ell) two hd positive tau fA cumulant Q.card
        (fun label => z (increasing.symm label)) := by
    simpa only [actualNextLayerCoherentCumulant,
      Definition514Remark517CardinalityCumulant.toNormalizedCoherent_value,
      Definition514Remark517CardinalityCumulant.onCarrier, cardinalFamily, cardinalValue,
      permutation, enumerated, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply] using invariant
  exact read.trans (representativeRead.trans normalizedRead)

/-- Genuine input L1 propagates to the coherent representative by its
proved AE equality with the original raw marked class sum. -/
theorem actualNextLayerCoherentCumulant_integrable (Q : Finset ℕ) :
    Integrable ((actualNextLayerCoherentCumulant (ell := ell) two hd positive tau fA cumulant).coherent.value Q) :=
  (actualNextLayerRawCumulant_integrable parameters ell two hd positive tau f0 finite fA factorL1
    cumulant previousL1 Q).congr
      (actualNextLayerCoherentCumulant_ae_eq_raw two hd positive tau fA cumulant
        ellPositive f0 finite factorL1 previousL1 Q).symm

/-- Equation (5.61) with the actual normalized next cumulant, on the same
original output measure. Finite subset restrictions pull the proved raw
AE equalities to one common set of full root configurations. -/
theorem ae_actualRegularClassMarkedProducts_sum_eq_coherent_nextLayer (s : ℕ) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑' cls : Definition511F parameters ell s,
        actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head) =
        ∑' H : {H : Finset ℕ // H ⊆ Finset.Icc 1 s},
          (actualNextLayerCoherentCumulant (ell := ell) two hd positive tau fA cumulant).coherent.value H.1
              (fun label => (paperConfigurationMeasurableEquiv d s).symm head ⟨label.1, H.2 label.2⟩) *
            ∏ root : {root : ℕ // root ∈ Finset.Icc 1 s \ H.1},
              actualNextLayerFactor parameters ell two hd positive tau fA
                ((paperConfigurationMeasurableEquiv d s).symm head
                  ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  letI : Fintype {H : Finset ℕ // H ⊆ Finset.Icc 1 s} :=
    Fintype.subtype (Finset.Icc 1 s).powerset (fun _ => Finset.mem_powerset)
  have each (H : {H : Finset ℕ // H ⊆ Finset.Icc 1 s}) :=
    (actualRootRestriction_quasiMeasurePreserving (d := d) H.property).ae
      (actualNextLayerCoherentCumulant_ae_eq_raw two hd positive tau fA cumulant
        ellPositive f0 finite factorL1 previousL1 H.val)
  have pulled := ((measurePreserving_paperConfigurationToConfiguration d s).symm
    (paperConfigurationMeasurableEquiv d s)).quasiMeasurePreserving.ae (ae_all_iff.mpr each)
  filter_upwards [ae_actualRegularClassMarkedProducts_sum_eq_nextLayer (s := s) (ell := ell)
    two hd positive tau fA cumulant f0 finite factorL1 previousL1, pulled] with head expansion same
  exact expansion.trans (tsum_congr fun H => congrArg (fun value => value * _) (same H).symm)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
