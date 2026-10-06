module

public import Boltzmann.HardSphere.Definition514NormalizedComponentMeasure

/-!
# Root-coordinate decomposition for Definition 5.14

The nonroot integration variables were split in C473/C478, while the paper's
factorization also evaluates each single-component term at its own root
phase.  This file restricts the same actual C461 line equivalence to root
lines and lifts it to a measurable, volume-preserving equivalence of root
configuration spaces.  The discarded factors are written directly on the
normalized exact Definition-5.7 `T` representatives from C472.

This is a coordinate decomposition only.  It neither asserts that the
Penrose integrand is component-local nor factors an operator or integral,
and it does not prove (5.58), (5.61), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical

noncomputable section

private def rootSubtypeSumSigma
    {β ι : Type*} {γ : ι → Type*}
    (p : β → Prop) (q : (i : ι) → γ i → Prop) :
    {part : β ⊕ (Σ i, γ i) //
      Sum.elim p (fun entry => q entry.1 entry.2) part} ≃
      {line : β // p line} ⊕ (Σ i, {line : γ i // q i line}) where
  toFun
    | ⟨Sum.inl line, hline⟩ => Sum.inl ⟨line, hline⟩
    | ⟨Sum.inr ⟨i, line⟩, hline⟩ => Sum.inr ⟨i, ⟨line, hline⟩⟩
  invFun
    | Sum.inl ⟨line, hline⟩ => ⟨Sum.inl line, hline⟩
    | Sum.inr ⟨i, ⟨line, hline⟩⟩ => ⟨Sum.inr ⟨i, line⟩, hline⟩
  left_inv := by rintro ⟨(_ | ⟨_, _⟩), _⟩ <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, ⟨_, _⟩⟩) <;> rfl

private def rootComponentPhaseEquiv
    {α β ι : Type*} {γ : ι → Type*} (d : ℕ)
    (e : α ≃ β ⊕ (Σ i, γ i)) :
    ((β → PhasePoint d) × (∀ i, γ i → PhasePoint d)) ≃ᵐ
      (α → PhasePoint d) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (β → PhasePoint d))
    (MeasurableEquiv.piCurry (fun (_i : ι) (_j : γ _i) => PhasePoint d)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : β ⊕ (Σ i, γ i) => PhasePoint d)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : α => PhasePoint d) e.symm)

private theorem rootComponentPhaseEquiv_measurePreserving
    {α β ι : Type*} {γ : ι → Type*}
    [Fintype α] [Fintype β] [Fintype ι] [∀ i, Fintype (γ i)]
    (d : ℕ) (e : α ≃ β ⊕ (Σ i, γ i)) :
    MeasurePreserving (rootComponentPhaseEquiv d e)
      ((volume : Measure (β → PhasePoint d)).prod
        (volume : Measure (∀ i, γ i → PhasePoint d)))
      (volume : Measure (α → PhasePoint d)) := by
  haveI : SigmaFinite (Measure.pi fun _ : β =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  haveI : ∀ i : ι, SigmaFinite (Measure.pi fun _ : γ i =>
      (volume : Measure (PhasePoint d))) := fun _ => Measure.pi.sigmaFinite _
  haveI : SigmaFinite (Measure.pi fun i : ι =>
      Measure.pi fun _ : γ i => (volume : Measure (PhasePoint d))) :=
    Measure.pi.sigmaFinite _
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

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residual := canonicalComponentRestrictionLabeledMolecule M.1
  (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev normalizedSingle (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

/-- Restrict the actual C461 line partition to root lines, with each
discarded branch carried by its normalized exact `T` representative. -/
def definition514RootLineEquivResidualAndNormalizedSingleComponents :
    RootLine M.1.data.layers ≃
      RootLine (residual M Hprev).data.layers ⊕
        (Σ root : Definition514SingleRoot M Hprev,
          RootLine (normalizedSingle M Hprev root).data.layers) := by
  let p := Sum.elim (residual M Hprev).data.layers.IsRootLine
    (fun entry : Σ root : Definition514SingleRoot M Hprev,
        (normalizedSingle M Hprev root).data.incidence.Line =>
      (normalizedSingle M Hprev entry.1).data.layers.IsRootLine entry.2)
  have hpart (part : (residual M Hprev).data.incidence.Line ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        (normalizedSingle M Hprev root).data.incidence.Line)) :
      p part ↔ M.1.data.layers.IsRootLine
        ((definition514LineEquivResidualAndSingleComponents M Hprev).symm part) := by
    have h := definition514LineEquivResidualAndSingleComponents_symm_isRootLine
      M Hprev part
    cases part <;> exact h.symm
  exact ((definition514LineEquivResidualAndSingleComponents M Hprev).symm.subtypeEquiv
    (p := p) (q := M.1.data.layers.IsRootLine) hpart).symm.trans
      (rootSubtypeSumSigma (residual M Hprev).data.layers.IsRootLine
        (fun root line =>
          (normalizedSingle M Hprev root).data.layers.IsRootLine line))

/-- The inverse root decoder reads the same original raw line as C461's
full inverse on both the residual and normalized-single branches. -/
theorem definition514RootLineEquivResidualAndNormalizedSingleComponents_symm_val
    (part : RootLine (residual M Hprev).data.layers ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        RootLine (normalizedSingle M Hprev root).data.layers)) :
    ((definition514RootLineEquivResidualAndNormalizedSingleComponents
      M Hprev).symm part).1 =
      (definition514LineEquivResidualAndSingleComponents M Hprev).symm
        (Sum.map Subtype.val (fun entry => ⟨entry.1, entry.2.1⟩) part) := by
  cases part <;> rfl

/-- Root configurations on the residual and normalized exact `T` family
form the actual root configuration of the original molecule. -/
def definition514RootConfigurationMeasurableEquiv (d : ℕ) :
    (MoleculeRootConfiguration d (residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeRootConfiguration d (normalizedSingle M Hprev root).data)) ≃ᵐ
      MoleculeRootConfiguration d M.1.data :=
  rootComponentPhaseEquiv d
    (definition514RootLineEquivResidualAndNormalizedSingleComponents M Hprev)

/-- The root-coordinate decomposition preserves the genuine finite product
phase Lebesgue volume.  Although Proposition 5.16 keeps roots as parameters,
this records the exact measurable Jacobian-one coordinate bridge. -/
theorem measurePreserving_definition514RootConfigurationMeasurableEquiv
    (d : ℕ) :
    MeasurePreserving (definition514RootConfigurationMeasurableEquiv M Hprev d)
      ((volume : Measure (MoleculeRootConfiguration d (residual M Hprev).data)).prod
        (volume : Measure (∀ root : Definition514SingleRoot M Hprev,
          MoleculeRootConfiguration d (normalizedSingle M Hprev root).data)))
      volume :=
  rootComponentPhaseEquiv_measurePreserving d
    (definition514RootLineEquivResidualAndNormalizedSingleComponents M Hprev)

end

end Boltzmann.HardSphere
