module

public import Boltzmann.Molecule.AssociatedIntegral
public import Boltzmann.Kinetic.Mass

/-!
# The literal initial shear in equation (5.93) and its input factors

The real displacement duration is `(ell1[p] - 1) * tau`, with subtraction
in the reals. Its agreement with the actual nonnegative evaluation time
is proved on the existing positive-lowest-layer domain. Genuine molecule
well-formedness fixes both endpoints of every initial link, so the exact
distance, threshold and supplied boundary convention survive the shear.

For lowest layer one, the forward action on the full raw line product and
link factor is exactly Q from (3.13); the equivalent inverse-input identity
is also proved. Arbitrary admissible boundary witnesses are not identified.
No flow composition, integrability, quotient or weighted (5.88) is asserted.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Kinetic
open scoped BigOperators NNReal

noncomputable section

/-- The printed real duration of the initial T1 shear in equation (5.93). -/
def equation593InitialShearDuration (data : MoleculeData) (tau : ℝ)
    (line : data.incidence.Line) : ℝ :=
  ((data.layers.startLayer line).1 - (1 : ℝ)) * tau

/-- The actual full normalized initial shear, with its literal inverse.
The particle and velocity carriers are unchanged. -/
def equation593InitialShearMeasurableEquiv {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence) (tau : ℝ) :
    Boltzmann.Configuration d data.incidence.lineCount ≃ᵐ
      Boltzmann.Configuration d data.incidence.lineCount :=
  MeasurableEquiv.piCongrRight fun label ↦
    freeTransportMeasurableEquiv
      (equation593InitialShearDuration data tau (labels.symm label))

/-- On the actual source domain the natural predecessor in the evaluation
time equals the printed REAL subtraction in the displacement. -/
theorem equation593InitialShearDuration_eq_associatedInputStartTime
    {data : MoleculeData} (hLo : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (line : data.incidence.Line) :
    equation593InitialShearDuration data (tau.1 : ℝ) line =
      (associatedInputStartTime hLo tau line : ℝ) := by
  unfold equation593InitialShearDuration associatedInputStartTime
  rw [NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (one_le_associatedInput_startLayer hLo line), Nat.cast_one]

private theorem equation593InitialShear_linkEnd_fixed
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) (tau : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) (endEdge : data.incidence.BottomEnd)
    (hend : data.links.EndIncident link endEdge) :
    equation593InitialShearMeasurableEquiv labels tau z
        (labels (data.incidence.lineOfEdge endEdge.1)) =
      z (labels (data.incidence.lineOfEdge endEdge.1)) := by
  have hstart : (data.layers.startLayer
      (data.incidence.lineOfEdge endEdge.1)).1 = 1 :=
    wellFormed.linkStartsAtOne link endEdge hend
  change freeTransport
    (equation593InitialShearDuration data tau
      (labels.symm (labels (data.incidence.lineOfEdge endEdge.1)))) _ = _
  rw [Equiv.symm_apply_apply]
  simp only [equation593InitialShearDuration, hstart, Nat.cast_one,
    sub_self, zero_mul, freeTransport_zero]

/-- Genuine link-start well-formedness, not an extra lifespan premise,
preserves every unordered initial-link distance under the initial shear. -/
theorem initialLinkDistance_comp_equation593InitialShear
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) (tau : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) :
    initialLinkDistance wellFormed labels
        (equation593InitialShearMeasurableEquiv labels tau z) link =
      initialLinkDistance wellFormed labels z link := by
  obtain ⟨⟨first, second⟩, hends⟩ := Sym2.mk_surjective (data.links.linkEnds link)
  have hpair : data.links.linkEnds link = Sym2.mk first second := hends.symm
  have hfirst : data.links.EndIncident link first := by
    simp [InitialLinkData.EndIncident, hpair]
  have hsecond : data.links.EndIncident link second := by
    simp [InitialLinkData.EndIncident, hpair]
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk wellFormed labels _ link
    first second hpair,
    initialLinkDistance_eq_of_linkEnds_eq_mk wellFormed labels z link
      first second hpair,
    equation593InitialShear_linkEnd_fixed wellFormed labels tau z link first hfirst,
    equation593InitialShear_linkEnd_fixed wellFormed labels tau z link second hsecond]

/-- The entire equation-(3.9) factor is unchanged, including its literal
epsilon, real far factor and SAME explicit boundary choice on every link. -/
theorem initialLinkFactor_comp_equation593InitialShear
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon tau : ℝ) (z : Boltzmann.Configuration d data.incidence.lineCount) :
    initialLinkFactor wellFormed labels boundary epsilon
        (equation593InitialShearMeasurableEquiv labels tau z) =
      initialLinkFactor wellFormed labels boundary epsilon z := by
  unfold initialLinkFactor
  apply Finset.prod_congr rfl
  intro link _
  unfold initialLinkSingleFactor
  rw [initialLinkDistance_comp_equation593InitialShear]

/-- The inverse initial shear also preserves the SAME selected boundary
factor; no equality between arbitrary admissible witness records is used. -/
theorem initialLinkFactor_comp_equation593InitialShear_symm
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon tau : ℝ) (z : Boltzmann.Configuration d data.incidence.lineCount) :
    initialLinkFactor wellFormed labels boundary epsilon
        ((equation593InitialShearMeasurableEquiv labels tau).symm z) =
      initialLinkFactor wellFormed labels boundary epsilon z := by
  have h := initialLinkFactor_comp_equation593InitialShear wellFormed labels
    boundary epsilon tau ((equation593InitialShearMeasurableEquiv labels tau).symm z)
  simpa only [MeasurableEquiv.apply_symm_apply] using h.symm

private theorem associatedInputShiftedPhase_eq_equation593InitialShear
    {d : ℕ} {data : MoleculeData} (hOne : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (line : data.incidence.Line) :
    associatedInputShiftedPhase labels tau z line =
      equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) z (labels line) := by
  have hLo : 1 ≤ data.layers.bounds.ellLo := by omega
  have hduration : (associatedInputSpatialShiftDuration tau line : ℝ) =
      equation593InitialShearDuration data (tau.1 : ℝ) line := by
    rw [equation593InitialShearDuration_eq_associatedInputStartTime hLo]
    simp only [associatedInputSpatialShiftDuration, associatedInputStartTime, hOne]
  change freeTransport (associatedInputSpatialShiftDuration tau line : ℝ)
      (z (labels line)) =
    freeTransport (equation593InitialShearDuration data (tau.1 : ℝ)
      (labels.symm (labels line))) (z (labels line))
  rw [Equiv.symm_apply_apply, hduration]

/-- At lowest layer one, T1 gives precisely every shifted density factor
of (3.13), over the entire original line carrier with unchanged times/fA. -/
theorem associatedInputLineProduct_eq_equation593InitialShear
    {d : ℕ} {data : MoleculeData} (hLo : 1 ≤ data.layers.bounds.ellLo)
    (hOne : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    (∏ line : data.incidence.Line,
      fA (associatedInputStartTime hLo tau line)
        (associatedInputShiftedPhase labels tau z line)) =
    ∏ line : data.incidence.Line,
      fA (associatedInputStartTime hLo tau line)
        (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) z (labels line)) := by
  apply Finset.prod_congr rfl
  intro line _
  rw [associatedInputShiftedPhase_eq_equation593InitialShear hOne]

/-- The exact forward T1 action on the raw boundary/line product is Q.
This is the paper's `R1^{-1}` input action, at explicit lowest layer one. -/
theorem associatedInputQ_ofBoundary_eq_equation593InitialShear
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (hOne : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (z : Boltzmann.Configuration d data.incidence.lineCount) :
    associatedInputQ (by omega) labels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary wellFormed labels epsilon boundary) z =
      initialLinkFactor wellFormed labels boundary epsilon
          (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) z) *
        ∏ line : data.incidence.Line,
          fA (associatedInputStartTime (by omega) tau line)
            (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) z
              (labels line)) := by
  rw [initialLinkFactor_comp_equation593InitialShear]
  unfold associatedInputQ AdmissibleInitialLinkFactor.ofBoundary
  rw [associatedInputLineProduct_eq_equation593InitialShear _ hOne]

/-- Equivalently, inverse T1 removes the spatial shifts from the actual Q,
with the same epsilon and per-link boundary convention, including equality. -/
theorem associatedInputQ_ofBoundary_comp_equation593InitialShear_symm
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (hOne : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (z : Boltzmann.Configuration d data.incidence.lineCount) :
    associatedInputQ (by omega) labels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary wellFormed labels epsilon boundary)
        ((equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ)).symm z) =
      initialLinkFactor wellFormed labels boundary epsilon z *
        ∏ line : data.incidence.Line,
          fA (associatedInputStartTime (by omega) tau line) (z (labels line)) := by
  have h := associatedInputQ_ofBoundary_eq_equation593InitialShear wellFormed
    hOne labels tau fA boundary epsilon
    ((equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ)).symm z)
  simpa only [MeasurableEquiv.apply_symm_apply] using h

end

end Boltzmann.Molecule
