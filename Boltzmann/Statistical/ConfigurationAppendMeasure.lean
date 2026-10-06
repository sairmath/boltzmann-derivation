module

public import Boltzmann.Statistical.ConfigurationAppend
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concatenation of configurations preserves the product phase measure

Locked source: arXiv:2408.07818v3, equations (1.8) and (1.11), printed pages
4-5; Definition 4.8, equations (4.17)-(4.18), printed page 37.

The correlation functions integrate an `(s+n)`-particle density over its last
`n` phase variables at a fixed configuration of the first `s`.  This file
makes the concatenation `appendConfiguration` a measure-preserving measurable
equivalence between the pair of blocks and the combined configuration, and
draws the Fubini consequence: an integrable `(s+n)`-particle function has an
integrable `n`-particle tail at almost every retained configuration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open MeasureTheory

noncomputable section

/-- Concatenation as a measurable equivalence: the two blocks form a sum-indexed
product, reindexed by `finSumFinEquiv`. -/
def configurationAppendMeasurableEquiv (d s n : ℕ) :
    (Boltzmann.Configuration d s × Boltzmann.Configuration d n) ≃ᵐ
      Boltzmann.Configuration d (s + n) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin n ↦ Boltzmann.PhasePoint d)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (s + n) ↦ Boltzmann.PhasePoint d) finSumFinEquiv)

theorem configurationAppendMeasurableEquiv_apply (d s n : ℕ)
    (z : Boltzmann.Configuration d s × Boltzmann.Configuration d n) :
    configurationAppendMeasurableEquiv d s n z = appendConfiguration z.1 z.2 := by
  funext a
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · simp [configurationAppendMeasurableEquiv, appendConfiguration,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]
  · simp [configurationAppendMeasurableEquiv, appendConfiguration,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]

/-- Concatenation preserves the product Lebesgue phase measure. -/
theorem measurePreserving_configurationAppendMeasurableEquiv (d s n : ℕ) :
    MeasurePreserving (configurationAppendMeasurableEquiv d s n)
      ((volume : Measure (Boltzmann.Configuration d s)).prod
        (volume : Measure (Boltzmann.Configuration d n)))
      (volume : Measure (Boltzmann.Configuration d (s + n))) := by
  have hsum : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin n ↦ Boltzmann.PhasePoint d)).symm
      ((volume : Measure (Boltzmann.Configuration d s)).prod
        (volume : Measure (Boltzmann.Configuration d n)))
      (volume : Measure (Fin s ⊕ Fin n → Boltzmann.PhasePoint d)) := by
    convert measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin s ⊕ Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))) using 1 <;> rfl
  have hcongr : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (s + n) ↦ Boltzmann.PhasePoint d) finSumFinEquiv)
      (volume : Measure (Fin s ⊕ Fin n → Boltzmann.PhasePoint d))
      (volume : Measure (Boltzmann.Configuration d (s + n))) :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (s + n) ↦ Boltzmann.PhasePoint d)
      finSumFinEquiv
  exact hsum.trans hcongr

/-- **Fubini for tails.**  An integrable `(s+n)`-particle function has an
integrable `n`-particle tail at almost every retained configuration. -/
theorem Integrable.ae_integrable_tail_of_append {d s n : ℕ}
    {F : Boltzmann.Configuration d (s + n) → ℝ} (hF : Integrable F) :
    ∀ᵐ z : Boltzmann.Configuration d s,
      Integrable fun zTail : Boltzmann.Configuration d n ↦ F (appendConfiguration z zTail) := by
  haveI : SigmaFinite (volume : Measure (Boltzmann.Configuration d s)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Boltzmann.Configuration d n)) :=
    Measure.pi.sigmaFinite _
  let e := configurationAppendMeasurableEquiv d s n
  have hG : Integrable (F ∘ e)
      ((volume : Measure (Boltzmann.Configuration d s)).prod
        (volume : Measure (Boltzmann.Configuration d n))) :=
    ((measurePreserving_configurationAppendMeasurableEquiv d s n).integrable_comp_emb
      e.measurableEmbedding).mpr hF
  filter_upwards [hG.prod_right_ae] with z hz
  refine hz.congr (Filter.Eventually.of_forall fun zTail ↦ ?_)
  show F (e (z, zTail)) = F (appendConfiguration z zTail)
  rw [configurationAppendMeasurableEquiv_apply]

end

end Boltzmann.Statistical
