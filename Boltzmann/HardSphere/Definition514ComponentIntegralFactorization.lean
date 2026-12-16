module

public import Boltzmann.HardSphere.Definition514ComponentProductMeasure
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integration of explicit component-local products

The actual C473 residual/single-component product volume is used throughout.
The functions here are literally a residual factor times one factor of each
single-component coordinate. No localization of a prescribed-flow operator,
reduction indicator, or actual Penrose integrand is assumed or claimed.

The nonnegative result needs only AE measurability of the individual factors;
infinite integrals and empty finite products retain their usual conventions.
The real result assumes each individual factor is integrable and derives
both actual product integrability and integrability on the original nonroot
carrier before stating the integral formulas. No root coordinate is changed
or integrated out. This is not (5.58), (5.60), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace MeasureTheory

open scoped ENNReal

noncomputable section

private theorem aemeasurable_finite_coordinate_prod
    {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    AEMeasurable (fun x : ∀ i, X i => ∏ i, f i (x i)) (Measure.pi μ) := by
  exact Finset.aemeasurable_fun_prod Finset.univ fun i _ =>
    (hf i).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval μ i)

private theorem lintegral_fin_nat_coordinate_prod
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    (∫⁻ x : ∀ i, X i, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        _ = ∫⁻ x : X 0 × (∀ i : Fin n, X i.succ),
            f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
            ∂(μ 0).prod (Measure.pi fun i : Fin n => μ i.succ) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.piFinSuccAbove X 0).symm.measurableEmbedding]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero]
          simp only [Fin.zero_succAbove]
          rfl
        _ = (∫⁻ x, f 0 x ∂μ 0) *
            ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by
          rw [lintegral_prod_mul (hf 0)
            (aemeasurable_finite_coordinate_prod (fun i : Fin n => hf i.succ)),
            ih (fun i : Fin n => hf i.succ)]
        _ = _ := (Fin.prod_univ_succ
          (fun i : Fin (n + 1) => ∫⁻ x, f i x ∂μ i)).symm

/-- Finite dependent-product Tonelli for coordinate-local nonnegative
factors. AE measurability is sufficient; no integral is assumed finite. -/
theorem lintegral_fintype_prod_eq_prod
    {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    (∫⁻ x : ∀ i, X i, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft X e).measurableEmbedding]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_nat_coordinate_prod (fun i => hf (e i))

end

end MeasureTheory

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical
open scoped ENNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residualNonroot (d : ℕ) :=
  MoleculeNonrootConfiguration d
    (canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)).data

private abbrev singleNonroot (d : ℕ) (root : Definition514SingleRoot M Hprev) :=
  MoleculeNonrootConfiguration d
    (canonicalComponentRestrictionLabeledMolecule M.1
      {definition57ExactComponentOfLine M.1 root.1}).data

private theorem sigmaFinite_nonroot_volume (d : ℕ) (data : MoleculeData) :
    SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d data)) :=
  Measure.pi.sigmaFinite _

/-- Exact nonnegative factorization on C473's actual component product,
and on the original nonroot carrier through the inverse of that SAME map.
No root data, indicator, or dynamics factor is being localized here. -/
theorem definition514_component_lintegral_factorization (d : ℕ)
    (residualFactor : residualNonroot M Hprev d → ℝ≥0∞)
    (singleFactor : ∀ i : Definition514SingleRoot M Hprev,
      singleNonroot M Hprev d i → ℝ≥0∞)
    (hresidual : AEMeasurable residualFactor volume)
    (hsingle : ∀ i, AEMeasurable (singleFactor i) volume) :
    let e := definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d
    let μ := (volume : Measure (residualNonroot M Hprev d)).prod
      (volume : Measure (∀ i : Definition514SingleRoot M Hprev,
        singleNonroot M Hprev d i))
    (∫⁻ z, residualFactor z.1 * ∏ i, singleFactor i (z.2 i) ∂μ) =
        (∫⁻ r, residualFactor r) * ∏ i, ∫⁻ s, singleFactor i s ∧
      (∫⁻ z : MoleculeNonrootConfiguration d M.1.data,
        residualFactor (e.symm z).1 * ∏ i, singleFactor i ((e.symm z).2 i)) =
        (∫⁻ r, residualFactor r) * ∏ i, ∫⁻ s, singleFactor i s := by
  haveI : SigmaFinite (volume : Measure (residualNonroot M Hprev d)) :=
    sigmaFinite_nonroot_volume d _
  haveI : ∀ i : Definition514SingleRoot M Hprev,
      SigmaFinite (volume : Measure (singleNonroot M Hprev d i)) :=
    fun _ => sigmaFinite_nonroot_volume d _
  haveI : SigmaFinite (volume : Measure (∀ i : Definition514SingleRoot M Hprev,
      singleNonroot M Hprev d i)) := Measure.pi.sigmaFinite _
  let F := fun z : residualNonroot M Hprev d ×
      (∀ i : Definition514SingleRoot M Hprev, singleNonroot M Hprev d i) =>
    residualFactor z.1 * ∏ i, singleFactor i (z.2 i)
  have hprod := lintegral_prod_mul hresidual
    (aemeasurable_finite_coordinate_prod hsingle)
  rw [lintegral_fintype_prod_eq_prod hsingle] at hprod
  let e := definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d
  have hchange :=
    (measurePreserving_definition514ComponentNonrootConfigurationMeasurableEquiv
      M Hprev d).symm.lintegral_comp_emb e.symm.measurableEmbedding F
  exact ⟨hprod, hchange.trans hprod⟩

/-- Integrability of the actual separated component product and its pullback
to original nonroot coordinates is derived from the individual L1 inputs.
Both real integral identities retain the same canonical component map. -/
theorem definition514_component_integrable_and_integral_factorization (d : ℕ)
    (residualFactor : residualNonroot M Hprev d → ℝ)
    (singleFactor : ∀ i : Definition514SingleRoot M Hprev,
      singleNonroot M Hprev d i → ℝ)
    (hresidual : Integrable residualFactor)
    (hsingle : ∀ i, Integrable (singleFactor i)) :
    let e := definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d
    let μ := (volume : Measure (residualNonroot M Hprev d)).prod
      (volume : Measure (∀ i : Definition514SingleRoot M Hprev,
        singleNonroot M Hprev d i))
    let F := fun z : residualNonroot M Hprev d ×
      (∀ i : Definition514SingleRoot M Hprev, singleNonroot M Hprev d i) =>
        residualFactor z.1 * ∏ i, singleFactor i (z.2 i)
    Integrable F μ ∧ Integrable (fun z => F (e.symm z)) ∧
      (∫ z, F z ∂μ) = (∫ r, residualFactor r) * ∏ i, ∫ s, singleFactor i s ∧
      (∫ z : MoleculeNonrootConfiguration d M.1.data, F (e.symm z)) =
        (∫ r, residualFactor r) * ∏ i, ∫ s, singleFactor i s := by
  haveI : SigmaFinite (volume : Measure (residualNonroot M Hprev d)) :=
    sigmaFinite_nonroot_volume d _
  haveI : ∀ i : Definition514SingleRoot M Hprev,
      SigmaFinite (volume : Measure (singleNonroot M Hprev d i)) :=
    fun _ => sigmaFinite_nonroot_volume d _
  haveI : SigmaFinite (volume : Measure (∀ i : Definition514SingleRoot M Hprev,
      singleNonroot M Hprev d i)) := Measure.pi.sigmaFinite _
  haveI : SFinite (volume : Measure (residualNonroot M Hprev d)) :=
    @instSFiniteOfSigmaFinite _ _ _ (sigmaFinite_nonroot_volume d _)
  haveI : SFinite (volume : Measure (∀ i : Definition514SingleRoot M Hprev,
      singleNonroot M Hprev d i)) :=
    @instSFiniteOfSigmaFinite _ _ _ (Measure.pi.sigmaFinite _)
  let F := fun z : residualNonroot M Hprev d ×
      (∀ i : Definition514SingleRoot M Hprev, singleNonroot M Hprev d i) =>
    residualFactor z.1 * ∏ i, singleFactor i (z.2 i)
  have hF := hresidual.mul_prod (Integrable.fintype_prod_dep hsingle)
  have hprod := integral_prod_mul
    (μ := (volume : Measure (residualNonroot M Hprev d)))
    (ν := (volume : Measure (∀ i : Definition514SingleRoot M Hprev,
      singleNonroot M Hprev d i))) residualFactor
    (fun s : ∀ i : Definition514SingleRoot M Hprev, singleNonroot M Hprev d i =>
      ∏ i, singleFactor i (s i))
  rw [integral_fintype_prod_volume_eq_prod] at hprod
  let e := definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d
  have hmp :=
    (measurePreserving_definition514ComponentNonrootConfigurationMeasurableEquiv
      M Hprev d).symm
  have hback := hmp.integrable_comp_emb e.symm.measurableEmbedding (g := F)
  exact ⟨hF, hback.mpr hF, hprod, (hmp.integral_comp' F).trans hprod⟩

end

end Boltzmann.HardSphere
