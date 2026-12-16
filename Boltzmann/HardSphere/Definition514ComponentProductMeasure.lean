module

public import Boltzmann.HardSphere.Definition514CanonicalComponentDecomposition
public import Boltzmann.HardSphere.Proposition516Equation590LayeredConfiguration

/-!
# Actual component product coordinates in Proposition 5.16

The existing C461 carrier partition is lifted to measurable equivalences
preserving genuine product Lebesgue volume.  The residual and each single
component are the same canonical restrictions, with no new chart, quotient,
cardinality identification, or component qualification hypothesis.  Their
finish layers are inherited, so the same partition restricts to nonroot lines.
The final change of variables keeps the original root configuration and the
original normalized assembly chart fixed.

This closes the configuration/product-measure prerequisite of (5.60), not
the Penrose operator identity (5.59) or integral factorization (5.58).
Existing disjoint component-flow composition requires actual specified flows,
their coordinate commutation, and series Fubini conditions; the component
carrier partition alone does not supply the prescribed-flow or reduction
indicator independence.  No such desired identity is added as a premise.
There is no claim of (5.61), the recurrence, or Proposition 5.16 in full.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical
open scoped ENNReal

noncomputable section

private def componentPhaseEquiv
    {α β ι : Type*} {γ : ι → Type*} (d : ℕ)
    (e : α ≃ β ⊕ (Σ i, γ i)) :
    ((β → PhasePoint d) × (∀ i, γ i → PhasePoint d)) ≃ᵐ
      (α → PhasePoint d) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (β → PhasePoint d))
    (MeasurableEquiv.piCurry (fun (_i : ι) (_j : γ _i) => PhasePoint d)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : β ⊕ (Σ i, γ i) => PhasePoint d)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : α => PhasePoint d) e.symm)

private theorem componentPhaseEquiv_measurePreserving
    {α β ι : Type*} {γ : ι → Type*}
    [Fintype α] [Fintype β] [Fintype ι] [∀ i, Fintype (γ i)]
    (d : ℕ) (e : α ≃ β ⊕ (Σ i, γ i)) :
    MeasurePreserving (componentPhaseEquiv d e)
      ((volume : Measure (β → PhasePoint d)).prod
        (volume : Measure (∀ i, γ i → PhasePoint d)))
      (volume : Measure (α → PhasePoint d)) := by
  haveI : SigmaFinite (Measure.pi fun _ : β =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  haveI : ∀ i : ι, SigmaFinite (Measure.pi fun _ : γ i =>
      (volume : Measure (PhasePoint d))) := fun _ => Measure.pi.sigmaFinite _
  haveI : SigmaFinite (Measure.pi fun i : ι =>
      Measure.pi fun _ : γ i => (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  have hc := MeasureTheory.measurePreserving_finitePiCurry
    (fun (_i : ι) (_j : γ _i) => (volume : Measure (PhasePoint d)))
  have hi := MeasurePreserving.symm
    (MeasurableEquiv.piCurry (fun (_i : ι) (_j : γ _i) => PhasePoint d)) hc
  have hp := (MeasurePreserving.id
    (Measure.pi fun _ : β => (volume : Measure (PhasePoint d)))).prod hi
  have hs := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : β ⊕ (Σ i, γ i) => PhasePoint d)
  have he := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : α => PhasePoint d) e.symm
  exact he.comp (hs.comp hp)

private def subtypeSumSigma
    {β ι : Type*} {γ : ι → Type*}
    (p : β → Prop) (q : (i : ι) → γ i → Prop) :
    {part : β ⊕ (Σ i, γ i) // Sum.elim p (fun entry => q entry.1 entry.2) part} ≃
      {line : β // p line} ⊕ (Σ i, {line : γ i // q i line}) where
  toFun
    | ⟨Sum.inl line, hline⟩ => Sum.inl ⟨line, hline⟩
    | ⟨Sum.inr ⟨i, line⟩, hline⟩ => Sum.inr ⟨i, ⟨line, hline⟩⟩
  invFun
    | Sum.inl ⟨line, hline⟩ => ⟨Sum.inl line, hline⟩
    | Sum.inr ⟨i, ⟨line, hline⟩⟩ => ⟨Sum.inr ⟨i, line⟩, hline⟩
  left_inv := by rintro ⟨(_ | ⟨_, _⟩), _⟩ <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, ⟨_, _⟩⟩) <;> rfl

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residual := canonicalComponentRestrictionLabeledMolecule M.1
  (definition514CanonicalResidualComponents M.1 Hprev)
private abbrev single (root : Definition514SingleRoot M Hprev) :=
  canonicalComponentRestrictionLabeledMolecule M.1
    {definition57ExactComponentOfLine M.1 root.1}

/-- The actual inverse carrier decoder preserves the root predicate, because
canonical restriction retains the original finish layer and layer bounds. -/
theorem definition514LineEquivResidualAndSingleComponents_symm_isRootLine
    (part : (residual M Hprev).data.incidence.Line ⊕
      (Σ root : Definition514SingleRoot M Hprev, (single M Hprev root).data.incidence.Line)) :
    M.1.data.layers.IsRootLine
        ((definition514LineEquivResidualAndSingleComponents M Hprev).symm part) ↔
      Sum.elim (residual M Hprev).data.layers.IsRootLine
        (fun entry => (single M Hprev entry.1).data.layers.IsRootLine entry.2) part := by
  cases part <;> rfl

/-- Restrict the already proved raw-line partition to the actual nonroot
subtypes.  This does not reconstruct a new partition or assume root counts. -/
def definition514NonrootLineEquivResidualAndSingleComponents :
    NonrootLine M.1.data.layers ≃
      NonrootLine (residual M Hprev).data.layers ⊕
        (Σ root : Definition514SingleRoot M Hprev,
          NonrootLine (single M Hprev root).data.layers) := by
  let p := Sum.elim (fun line => ¬(residual M Hprev).data.layers.IsRootLine line)
    (fun entry : Σ root : Definition514SingleRoot M Hprev,
        (single M Hprev root).data.incidence.Line =>
      ¬(single M Hprev entry.1).data.layers.IsRootLine entry.2)
  have hpart (part : (residual M Hprev).data.incidence.Line ⊕
      (Σ root : Definition514SingleRoot M Hprev, (single M Hprev root).data.incidence.Line)) :
      p part ↔ ¬M.1.data.layers.IsRootLine
        ((definition514LineEquivResidualAndSingleComponents M Hprev).symm part) := by
    have h := definition514LineEquivResidualAndSingleComponents_symm_isRootLine
      M Hprev part
    cases part <;> exact (not_congr h).symm
  exact ((definition514LineEquivResidualAndSingleComponents M Hprev).symm.subtypeEquiv
    (p := p) (q := fun line => ¬M.1.data.layers.IsRootLine line) hpart).symm.trans
      (subtypeSumSigma (fun line => ¬(residual M Hprev).data.layers.IsRootLine line)
        (fun root line => ¬(single M Hprev root).data.layers.IsRootLine line))

/-- The nonroot inverse reads exactly the same original raw line as C461's
full inverse, on both residual and singleton-component branches. -/
theorem definition514NonrootLineEquivResidualAndSingleComponents_symm_val
    (part : NonrootLine (residual M Hprev).data.layers ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        NonrootLine (single M Hprev root).data.layers)) :
    ((definition514NonrootLineEquivResidualAndSingleComponents M Hprev).symm part).1 =
      (definition514LineEquivResidualAndSingleComponents M Hprev).symm
        (Sum.map Subtype.val (fun entry => ⟨entry.1, entry.2.1⟩) part) := by
  cases part <;> rfl

/-- Full phase configurations on the same residual and single components
are measurably equivalent to the original raw-line phase configuration. -/
def definition514ComponentConfigurationMeasurableEquiv (d : ℕ) :
    (((residual M Hprev).data.incidence.Line → PhasePoint d) ×
      (∀ root : Definition514SingleRoot M Hprev,
        (single M Hprev root).data.incidence.Line → PhasePoint d)) ≃ᵐ
      (M.1.data.incidence.Line → PhasePoint d) :=
  componentPhaseEquiv d (definition514LineEquivResidualAndSingleComponents M Hprev)

/-- The full component coordinate map preserves the actual finite product
of phase Lebesgue measures, including empty component products. -/
theorem measurePreserving_definition514ComponentConfigurationMeasurableEquiv (d : ℕ) :
    MeasurePreserving (definition514ComponentConfigurationMeasurableEquiv M Hprev d)
      ((volume : Measure ((residual M Hprev).data.incidence.Line → PhasePoint d)).prod
        (volume : Measure (∀ root : Definition514SingleRoot M Hprev,
          (single M Hprev root).data.incidence.Line → PhasePoint d))) volume :=
  componentPhaseEquiv_measurePreserving d
    (definition514LineEquivResidualAndSingleComponents M Hprev)

/-- The corresponding exact measurable equivalence on integrated nonroot
coordinates.  Root coordinates do not occur in this map. -/
def definition514ComponentNonrootConfigurationMeasurableEquiv (d : ℕ) :
    (MoleculeNonrootConfiguration d (residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (single M Hprev root).data)) ≃ᵐ
      MoleculeNonrootConfiguration d M.1.data :=
  componentPhaseEquiv d (definition514NonrootLineEquivResidualAndSingleComponents M Hprev)

/-- Nonroot component coordinates preserve genuine product Lebesgue volume;
no probability normalization or dynamics assumption is used. -/
theorem measurePreserving_definition514ComponentNonrootConfigurationMeasurableEquiv (d : ℕ) :
    MeasurePreserving (definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d)
      ((volume : Measure (MoleculeNonrootConfiguration d (residual M Hprev).data)).prod
        (volume : Measure (∀ root : Definition514SingleRoot M Hprev,
          MoleculeNonrootConfiguration d (single M Hprev root).data))) volume :=
  componentPhaseEquiv_measurePreserving d
    (definition514NonrootLineEquivResidualAndSingleComponents M Hprev)

/-- With the original normalized chart and root data fixed, the actual
assembled integral is an integral over the residual/single-component product.
Real integrability is transferred separately; the real and ENNReal integral
identities hold with their standard totalized conventions for arbitrary
integrands, with no assumed integrability, measurability or factorization. -/
theorem definition514_component_fixedRoot_integrals (d : ℕ)
    (labels : NormalizedLineLabeling M.1.data.incidence)
    (root : MoleculeRootConfiguration d M.1.data)
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (g : Configuration d M.1.data.incidence.lineCount → ℝ≥0∞) :
    let e := definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d
    let μ := (volume : Measure (MoleculeNonrootConfiguration d (residual M Hprev).data)).prod
      (volume : Measure (∀ index : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (single M Hprev index).data))
    (Integrable (fun z => f (assembleMoleculeConfiguration labels (root, e z))) μ ↔
      Integrable (fun z => f (assembleMoleculeConfiguration labels (root, z)))) ∧
    (∫ z, f (assembleMoleculeConfiguration labels (root, e z)) ∂μ) =
      (∫ z, f (assembleMoleculeConfiguration labels (root, z))) ∧
    (∫⁻ z, g (assembleMoleculeConfiguration labels (root, e z)) ∂μ) =
      (∫⁻ z, g (assembleMoleculeConfiguration labels (root, z))) := by
  let e := definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d
  have h := measurePreserving_definition514ComponentNonrootConfigurationMeasurableEquiv
    M Hprev d
  refine ⟨?_, h.integral_comp'
    (fun z => f (assembleMoleculeConfiguration labels (root, z))),
    h.lintegral_comp_emb e.measurableEmbedding
      (fun z => g (assembleMoleculeConfiguration labels (root, z)))⟩
  simpa only [Function.comp_def] using
    h.integrable_comp_emb e.measurableEmbedding
      (g := fun z => f (assembleMoleculeConfiguration labels (root, z)))

end

end Boltzmann.HardSphere
