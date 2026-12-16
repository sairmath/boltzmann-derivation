module

public import Boltzmann.HardSphere.Definition514InputProductFactorization
public import Boltzmann.HardSphere.Definition514NormalizedComponentMeasure

/-!
# Configuration-dependent input factorization in Definition 5.14

C476 partitions products which depend on the literal physical label.  The
input tensor in (5.60), however, also evaluates each factor at that line's
phase point.  This file proves the corresponding pointwise identity on the
actual C473/C478 component configuration coordinates.  The normalized
single-component formula displays the inverse ambient label swap explicitly.

This is the input-tensor algebra used after (5.59).  It does not localize a
Penrose operator or its indicators, factor an integral, or prove (5.58),
(5.61), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residual := canonicalComponentRestrictionLabeledMolecule M.1
  (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev single (root : Definition514SingleRoot M Hprev) :=
  definition514SingleComponent M Hprev root

private abbrev normalizedSingle (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

private def visibleComponentPhaseEquiv
    {α β ι : Type*} {γ : ι → Type*} (d : ℕ)
    (e : α ≃ β ⊕ (Σ i, γ i)) :
    ((β → PhasePoint d) × (∀ i, γ i → PhasePoint d)) ≃ᵐ
      (α → PhasePoint d) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (β → PhasePoint d))
    (MeasurableEquiv.piCurry (fun (_i : ι) (_j : γ _i) => PhasePoint d)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : β ⊕ (Σ i, γ i) => PhasePoint d)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : α => PhasePoint d) e.symm)

/-- The full component-coordinate equivalence evaluates an original line by
first decoding that line into its actual residual or single-component
branch.  This exposes the coordinate action hidden inside the measurable
equivalence and is used rather than treating the carriers as equal. -/
theorem definition514ComponentConfigurationMeasurableEquiv_apply_inverseLine
    (d : ℕ)
    (z : ((residual M Hprev).data.incidence.Line → PhasePoint d) ×
      (∀ root : Definition514SingleRoot M Hprev,
        (single M Hprev root).data.incidence.Line → PhasePoint d))
    (part : (residual M Hprev).data.incidence.Line ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        (single M Hprev root).data.incidence.Line)) :
    definition514ComponentConfigurationMeasurableEquiv M Hprev d z
        ((definition514LineEquivResidualAndSingleComponents M Hprev).symm part) =
      Sum.elim z.1 (fun entry => z.2 entry.1 entry.2) part := by
  change visibleComponentPhaseEquiv d
      (definition514LineEquivResidualAndSingleComponents M Hprev) z
        ((definition514LineEquivResidualAndSingleComponents M Hprev).symm part) = _
  unfold visibleComponentPhaseEquiv
  simp only [MeasurableEquiv.trans_apply]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases part <;> rfl

/-- A phase-dependent product over all original lines splits pointwise over
the actual canonical residual and discarded single components.  Both the
line coordinate and its literal physical label are transported through the
same C461/C473 decoder. -/
theorem definition514_configurationLabelProduct_eq_residual_mul_single
    (d : ℕ) {A : Type*} [CommMonoid A]
    (factor : ℕ → PhasePoint d → A)
    (z : ((residual M Hprev).data.incidence.Line → PhasePoint d) ×
      (∀ root : Definition514SingleRoot M Hprev,
        (single M Hprev root).data.incidence.Line → PhasePoint d)) :
    let e := definition514ComponentConfigurationMeasurableEquiv M Hprev d
    (∏ line : M.1.data.incidence.Line,
        factor (M.1.labels line) (e z line)) =
      (∏ line : (residual M Hprev).data.incidence.Line,
        factor ((residual M Hprev).labels line) (z.1 line)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (single M Hprev root).data.incidence.Line,
            factor ((single M Hprev root).labels line) (z.2 root line) := by
  let eLine := definition514LineEquivResidualAndSingleComponents M Hprev
  let e := definition514ComponentConfigurationMeasurableEquiv M Hprev d
  have h := eLine.symm.prod_comp
    (fun line : M.1.data.incidence.Line => factor (M.1.labels line) (e z line))
  rw [Fintype.prod_sum_type, Fintype.prod_sigma] at h
  calc
    _ = (∏ line : (residual M Hprev).data.incidence.Line,
          factor (M.1.labels (eLine.symm (Sum.inl line)))
            (e z (eLine.symm (Sum.inl line)))) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (single M Hprev root).data.incidence.Line,
            factor (M.1.labels (eLine.symm (Sum.inr ⟨root, line⟩)))
              (e z (eLine.symm (Sum.inr ⟨root, line⟩))) := h.symm
    _ = _ := by
      congr 1
      · apply Fintype.prod_congr
        intro line
        rw [definition514LineEquivResidualAndSingleComponents_symm_label
          M Hprev (Sum.inl line)]
        rw [definition514ComponentConfigurationMeasurableEquiv_apply_inverseLine
          M Hprev d z (Sum.inl line)]
        rfl
      · apply Fintype.prod_congr
        intro root
        apply Fintype.prod_congr
        intro line
        rw [definition514LineEquivResidualAndSingleComponents_symm_label
          M Hprev (Sum.inr ⟨root, line⟩)]
        rw [definition514ComponentConfigurationMeasurableEquiv_apply_inverseLine
          M Hprev d z (Sum.inr ⟨root, line⟩)]
        rfl

/-- The same coordinate action with every discarded component written on
its normalized exact Definition-5.7 `T` carrier.  Data equality makes the
phase carrier definitionally identical, while labels remain explicitly
different and are handled below by the inverse swap. -/
theorem definition514NormalizedComponentConfigurationMeasurableEquiv_apply_inverseLine
    (d : ℕ)
    (z : ((residual M Hprev).data.incidence.Line → PhasePoint d) ×
      (∀ root : Definition514SingleRoot M Hprev,
        (normalizedSingle M Hprev root).data.incidence.Line → PhasePoint d))
    (part : (residual M Hprev).data.incidence.Line ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        (normalizedSingle M Hprev root).data.incidence.Line)) :
    definition514NormalizedComponentConfigurationMeasurableEquiv M Hprev d z
        ((definition514LineEquivResidualAndSingleComponents M Hprev).symm part) =
      Sum.elim z.1 (fun entry => z.2 entry.1 entry.2) part := by
  exact definition514ComponentConfigurationMeasurableEquiv_apply_inverseLine
    M Hprev d z part

/-- Exact phase-dependent form of the outside-`Hprev` input tensor in
(5.60), on the normalized exact `T` family.  Each single factor recovers its
original physical label through the displayed inverse swap; no termwise
label fact is inferred from an aggregate product identity. -/
theorem definition514_configurationLabelProduct_outsidePrevious_eq_normalized
    (d : ℕ) {A : Type*} [CommMonoid A]
    (factor : ℕ → PhasePoint d → A)
    (z : ((residual M Hprev).data.incidence.Line → PhasePoint d) ×
      (∀ root : Definition514SingleRoot M Hprev,
        (normalizedSingle M Hprev root).data.incidence.Line → PhasePoint d)) :
    let e := definition514NormalizedComponentConfigurationMeasurableEquiv M Hprev d
    (∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1
        else factor (M.1.labels line) (e z line)) =
      (∏ line : (residual M Hprev).data.incidence.Line,
        if (residual M Hprev).labels line ∈ Hprev then 1
        else factor ((residual M Hprev).labels line) (z.1 line)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (normalizedSingle M Hprev root).data.incidence.Line,
            factor ((Equiv.swap (M.1.labels root.1) 1).symm
              ((normalizedSingle M Hprev root).labels line))
              (z.2 root line) := by
  let rawZ : ((residual M Hprev).data.incidence.Line → PhasePoint d) ×
      (∀ root : Definition514SingleRoot M Hprev,
        (single M Hprev root).data.incidence.Line → PhasePoint d) := z
  have hsplit := definition514_configurationLabelProduct_eq_residual_mul_single
    M Hprev d
      (fun label phase => if label ∈ Hprev then 1 else factor label phase) rawZ
  calc
    _ = (∏ line : (residual M Hprev).data.incidence.Line,
          if (residual M Hprev).labels line ∈ Hprev then 1
          else factor ((residual M Hprev).labels line) (z.1 line)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ line : (single M Hprev root).data.incidence.Line,
            (if (single M Hprev root).labels line ∈ Hprev then 1
            else factor ((single M Hprev root).labels line)
              (z.2 root line)) := hsplit
    _ = _ := by
      congr 1
      apply Fintype.prod_congr
      intro root
      apply Fintype.prod_congr
      intro line
      rw [ite_eq_right (definition514SingleComponent_label_not_mem_previous
        M Hprev root line)]
      exact congrArg (fun label => factor label (z.2 root line))
        ((Equiv.swap (M.1.labels root.1) 1).symm_apply_apply
          ((single M Hprev root).labels line)).symm

end

end Boltzmann.HardSphere
