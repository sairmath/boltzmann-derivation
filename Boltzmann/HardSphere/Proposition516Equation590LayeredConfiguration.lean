module

public import Boltzmann.HardSphere.Proposition516Equation589NonrootMeasure

/-!
# Layerwise product-volume coordinates for equation (5.90)

The first carrier identity in (5.89) is indexed by physical layers.  Before
using it inside (5.90), the corresponding finite product of phase coordinates
must be changed explicitly from a product over the sigma carrier to an
iterated product over layers and the lines in each layer.  This file proves
that currying is the required measurable, exactly volume-preserving
equivalence and composes it with the actual non-root carrier equivalence.

The proof is for finite dependent products of sigma-finite measures, not just
probability measures.  Thus it applies to the genuine Lebesgue volume on
phase space.  No input-density factorization, flow identity, epsilon power,
or full equation (5.90) is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace MeasureTheory

noncomputable section

/-- Currying a finite dependent family preserves its iterated product
measure.  This is the sigma-finite finite-product analogue of the existing
probability-measure `infinitePi` currying lemma. -/
theorem measurePreserving_finitePiCurry
    {ι : Type*} {κ : ι → Type*}
    {X : (i : ι) → κ i → Type*}
    [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i j, MeasurableSpace (X i j)]
    (μ : (i : ι) → (j : κ i) → Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.pi fun p : (i : ι) × κ i => μ p.1 p.2)
      (Measure.pi fun i : ι => Measure.pi (μ i)) := by
  let e := MeasurableEquiv.piCurry X
  refine ⟨e.measurable, ?_⟩
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  refine Measure.pi_eq fun s hs => ?_
  rw [e.symm.map_apply (Set.pi Set.univ s)]
  have hpreimage :
      e.symm ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ
          (fun i => Set.pi Set.univ (fun j => s ⟨i, j⟩)) := by
    simpa [e, MeasurableEquiv.coe_piCurry_symm] using
      (Set.uncurry_preimage_sigma_pi
        (s := (Set.univ : Set ι))
        (t := fun i : ι => (Set.univ : Set (κ i))) s)
  rw [hpreimage, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma fun p => μ p.1 p.2 (s p)).symm

end

end MeasureTheory

namespace Boltzmann.Molecule

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace MoleculeData

/-- The layerwise configuration carrier occurring after the first product
decomposition in (5.90). -/
abbrev Equation590LayeredNoncrossingConfiguration
    (data : MoleculeData) (d : ℕ) :=
  ∀ layer : AtomLayer data.layers.bounds,
    data.Equation589NoncrossingLayerLine layer → Boltzmann.PhasePoint d

/-- Curry tagged line coordinates into their literal physical-layer
families. -/
def equation590TaggedConfigurationCurryMeasurableEquiv
    (data : MoleculeData) (d : ℕ) :
    (data.Equation589TaggedNoncrossingLayerLine → Boltzmann.PhasePoint d) ≃ᵐ
      data.Equation590LayeredNoncrossingConfiguration d :=
  MeasurableEquiv.piCurry
    (fun (_layer : AtomLayer data.layers.bounds)
      (_line : data.Equation589NoncrossingLayerLine _layer) =>
        Boltzmann.PhasePoint d)

/-- The exact finite product of phase Lebesgue measures is unchanged by
layerwise currying. -/
theorem measurePreserving_equation590TaggedConfigurationCurryMeasurableEquiv
    (data : MoleculeData) (d : ℕ) :
    MeasurePreserving
      (data.equation590TaggedConfigurationCurryMeasurableEquiv d) := by
  exact MeasureTheory.measurePreserving_finitePiCurry
    (fun (_layer : AtomLayer data.layers.bounds)
      (_line : data.Equation589NoncrossingLayerLine _layer) =>
        (volume : Measure (Boltzmann.PhasePoint d)))

/-- Read a layerwise family in the original non-root coordinates.  The map
first uncarries the family and then uses each line's actual finish-layer tag. -/
def equation590LayeredNonrootConfigurationMeasurableEquiv
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    data.Equation590LayeredNoncrossingConfiguration d ≃ᵐ
      MoleculeNonrootConfiguration d data :=
  (data.equation590TaggedConfigurationCurryMeasurableEquiv d).symm.trans
    (data.equation589NonrootConfigurationMeasurableEquiv d hcoverage)

/-- The composed layerwise-to-non-root coordinate map preserves the genuine
product Lebesgue volume. -/
theorem measurePreserving_equation590LayeredNonrootConfigurationMeasurableEquiv
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    MeasurePreserving
      (data.equation590LayeredNonrootConfigurationMeasurableEquiv
        d hcoverage) := by
  exact
    (data.measurePreserving_equation589NonrootConfigurationMeasurableEquiv
      d hcoverage).comp
      (data.measurePreserving_equation590TaggedConfigurationCurryMeasurableEquiv
        d).symm

/-- Real integrability is equivalent after the exact layerwise coordinate
change. -/
theorem integrable_comp_equation590LayeredNonrootConfigurationMeasurableEquiv_iff
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (f : MoleculeNonrootConfiguration d data → ℝ) :
    Integrable (fun z =>
      f (data.equation590LayeredNonrootConfigurationMeasurableEquiv
        d hcoverage z)) ↔ Integrable f := by
  simpa only [Function.comp_def] using
    (data.measurePreserving_equation590LayeredNonrootConfigurationMeasurableEquiv
      d hcoverage).integrable_comp_emb
        (data.equation590LayeredNonrootConfigurationMeasurableEquiv
          d hcoverage).measurableEmbedding
        (g := f)

/-- The totalized real integral is unchanged by the exact layerwise
coordinate change. -/
theorem integral_comp_equation590LayeredNonrootConfigurationMeasurableEquiv
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (f : MoleculeNonrootConfiguration d data → ℝ) :
    (∫ z, f (data.equation590LayeredNonrootConfigurationMeasurableEquiv
      d hcoverage z)) = ∫ z, f z := by
  exact
    (data.measurePreserving_equation590LayeredNonrootConfigurationMeasurableEquiv
      d hcoverage).integral_comp' f

/-- The extended nonnegative integral is unchanged without an additional
measurability hypothesis on the integrand. -/
theorem lintegral_comp_equation590LayeredNonrootConfigurationMeasurableEquiv
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (f : MoleculeNonrootConfiguration d data → ℝ≥0∞) :
    (∫⁻ z, f (data.equation590LayeredNonrootConfigurationMeasurableEquiv
      d hcoverage z)) = ∫⁻ z, f z := by
  exact
    (data.measurePreserving_equation590LayeredNonrootConfigurationMeasurableEquiv
      d hcoverage).lintegral_comp_emb
        (data.equation590LayeredNonrootConfigurationMeasurableEquiv
          d hcoverage).measurableEmbedding f

end MoleculeData

end

end Boltzmann.Molecule
