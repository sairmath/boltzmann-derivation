module

public import Boltzmann.Statistical.ConfigurationAppend
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact head-tail configuration Fubini for equation (5.38)

After the particle-number shift in equation (5.38), the ambient tail has
`q + k` coordinates: the first `q = |M|_p - s` coordinates are retained
non-root particles and the last `k` coordinates are discarded particles.
This file constructs the literal measurable equivalence between that finite
configuration and its two ordered blocks.

The equivalence is induced by `Fin q ⊕ Fin k ≃ Fin (q + k)`, preserves
the exact finite-product phase volume, and has explicit formulas on both
blocks.  Bochner Fubini then gives the required iterated-integral formula
under one genuine full-integrand `Integrable` premise.  No molecule,
operator, quotient, coverage, or flow input is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-- Split a standard zero-based configuration into its first `q` and last
`k` coordinate blocks. -/
noncomputable def definition538ConfigurationHeadTailMeasurableEquiv
    (d q k : ℕ) :
    Boltzmann.Configuration d (q + k) ≃ᵐ
      Boltzmann.Configuration d q × Boltzmann.Configuration d k :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Fin (q + k) ↦ Boltzmann.PhasePoint d)
    (finSumFinEquiv : Fin q ⊕ Fin k ≃ Fin (q + k))).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin q ⊕ Fin k ↦ Boltzmann.PhasePoint d))

/-- The exact head-tail split preserves the literal product Lebesgue phase
volume, with no scalar normalization. -/
theorem measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
    (d q k : ℕ) :
    MeasurePreserving
      (definition538ConfigurationHeadTailMeasurableEquiv d q k)
      (volume : Measure (Boltzmann.Configuration d (q + k)))
      ((volume : Measure (Boltzmann.Configuration d q)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
  have reindex_preserving :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (q + k) ↦ Boltzmann.PhasePoint d)
      (finSumFinEquiv : Fin q ⊕ Fin k ≃ Fin (q + k))).symm
  have split_preserving :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
      (fun _ : Fin q ⊕ Fin k ↦ Boltzmann.PhasePoint d)
  have composed := split_preserving.comp reindex_preserving
  rw [Measure.volume_eq_prod] at composed
  simpa only [definition538ConfigurationHeadTailMeasurableEquiv,
    MeasurableEquiv.coe_trans, Function.comp_def] using composed

/-- The first output block reads the literal first `q` coordinates. -/
@[simp] theorem definition538ConfigurationHeadTailMeasurableEquiv_fst_apply
    {d q k : ℕ} (z : Boltzmann.Configuration d (q + k))
    (index : Fin q) :
    (definition538ConfigurationHeadTailMeasurableEquiv d q k z).1 index =
      z (Fin.castAdd k index) := by
  rfl

/-- The second output block reads the literal last `k` coordinates. -/
@[simp] theorem definition538ConfigurationHeadTailMeasurableEquiv_snd_apply
    {d q k : ℕ} (z : Boltzmann.Configuration d (q + k))
    (index : Fin k) :
    (definition538ConfigurationHeadTailMeasurableEquiv d q k z).2 index =
      z (Fin.natAdd q index) := by
  rfl

/-- The inverse split places every head coordinate back in the first
block. -/
@[simp] theorem
    definition538ConfigurationHeadTailMeasurableEquiv_symm_castAdd
    {d q k : ℕ}
    (parts : Boltzmann.Configuration d q × Boltzmann.Configuration d k)
    (index : Fin q) :
    (definition538ConfigurationHeadTailMeasurableEquiv d q k).symm parts
        (Fin.castAdd k index) = parts.1 index := by
  have h :=
    (definition538ConfigurationHeadTailMeasurableEquiv d q k).apply_symm_apply
      parts
  exact congrArg (fun value ↦ value.1 index) h

/-- The inverse split places every tail coordinate back in the final
block. -/
@[simp] theorem
    definition538ConfigurationHeadTailMeasurableEquiv_symm_natAdd
    {d q k : ℕ}
    (parts : Boltzmann.Configuration d q × Boltzmann.Configuration d k)
    (index : Fin k) :
    (definition538ConfigurationHeadTailMeasurableEquiv d q k).symm parts
        (Fin.natAdd q index) = parts.2 index := by
  have h :=
    (definition538ConfigurationHeadTailMeasurableEquiv d q k).apply_symm_apply
      parts
  exact congrArg (fun value ↦ value.2 index) h

/-- The inverse measurable split is exactly the pre-existing ordered
configuration concatenation, not merely an abstract bijection. -/
@[simp] theorem
    definition538ConfigurationHeadTailMeasurableEquiv_symm_apply
    {d q k : ℕ}
    (parts : Boltzmann.Configuration d q × Boltzmann.Configuration d k) :
    (definition538ConfigurationHeadTailMeasurableEquiv d q k).symm parts =
      Boltzmann.Statistical.configurationAppendEquiv d q k parts := by
  funext index
  refine Fin.addCases ?_ ?_ index
  · intro headIndex
    simp
  · intro tailIndex
    simp

/-- Bochner Fubini after the exact head-tail coordinate split.

The explicit integrability hypothesis prevents both the full integral and
the product integral from acquiring the totalized nonintegrable fallback. -/
theorem definition538_integral_configuration_eq_head_tail_integral
    {d q k : ℕ}
    (integrand : Boltzmann.Configuration d (q + k) → ℝ)
    (integrable : Integrable integrand) :
    (∫ z : Boltzmann.Configuration d (q + k), integrand z ∂volume) =
      ∫ head : Boltzmann.Configuration d q,
        ∫ tail : Boltzmann.Configuration d k,
          integrand
            (Boltzmann.Statistical.appendConfiguration head tail)
              ∂volume ∂volume := by
  let split := definition538ConfigurationHeadTailMeasurableEquiv d q k
  let transported :
      Boltzmann.Configuration d q × Boltzmann.Configuration d k → ℝ :=
    fun parts ↦ integrand (split.symm parts)
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d q)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin q ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin q ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d k)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  have transported_integrable : Integrable transported
      ((volume : Measure (Boltzmann.Configuration d q)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    exact
      ((measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
          d q k).symm
        |>.integrable_comp_emb split.symm.measurableEmbedding
          (g := integrand)).2 integrable
  calc
    (∫ z : Boltzmann.Configuration d (q + k), integrand z ∂volume) =
        ∫ parts : Boltzmann.Configuration d q ×
            Boltzmann.Configuration d k,
          transported parts
            ∂((volume : Measure (Boltzmann.Configuration d q)).prod
              (volume : Measure (Boltzmann.Configuration d k))) := by
      symm
      exact
        (measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
          d q k).symm |>.integral_comp' integrand
    _ = ∫ head : Boltzmann.Configuration d q,
          ∫ tail : Boltzmann.Configuration d k,
            transported (head, tail) ∂volume ∂volume :=
      integral_prod transported transported_integrable
    _ = ∫ head : Boltzmann.Configuration d q,
        ∫ tail : Boltzmann.Configuration d k,
          integrand
            (Boltzmann.Statistical.appendConfiguration head tail)
              ∂volume ∂volume := by
      simp only [transported, split,
        definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
        Boltzmann.Statistical.configurationAppendEquiv_apply]

end

end Boltzmann.HardSphere
