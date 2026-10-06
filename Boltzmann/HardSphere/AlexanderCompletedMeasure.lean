module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Preservation of completed measures by the actual almost-everywhere measurable map

If the displayed function f is almost-everywhere measurable and pushes μ
forward exactly to ν, that same function is measurable between the two
completed measurable spaces and preserves the completed measures. No
replacement measurable representative is installed as the actual map.

The type tags `NullMeasurableSpace` expose the completed source and target
sigma-algebras. This theorem deliberately makes no assertion that f is
measurable for the original uncompleted sigma-algebras.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory

/-- The same actual function with an exact pushforward law is measurable
between the completed source and target spaces. A target null-measurable
set is compared with a measurable representative and the almost-everywhere
comparison is transported using the genuine pushforward equality. -/
theorem measurable_completed_of_aemeasurable_map_eq
    {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : AEMeasurable f μ) (map_eq : Measure.map f μ = ν) :
    @Measurable (NullMeasurableSpace α μ) (NullMeasurableSpace β ν)
      (NullMeasurableSpace.instMeasurableSpace (μ := μ))
      (NullMeasurableSpace.instMeasurableSpace (μ := ν)) f := by
  intro s hs
  change @NullMeasurableSet α mα (f ⁻¹' (s : Set β)) μ
  have target : @NullMeasurableSet β mβ (s : Set β) ν := hs
  obtain ⟨t, ht, equal⟩ := target
  have mapped : (s : Set β) =ᵐ[Measure.map f μ] t := by
    simpa only [map_eq] using equal
  have pulled : f ⁻¹' (s : Set β) =ᵐ[μ] f ⁻¹' t := ae_of_ae_map hf mapped
  exact (hf.nullMeasurableSet_preimage ht).congr pulled.symm

/-- An exact pushforward law for the almost-everywhere measurable actual
map upgrades to literal measure preservation between the completions.
The function is unchanged; only the measurable spaces are explicitly
completed. No raw-Borel measurability assertion is inferred. -/
theorem measurePreserving_completed_of_aemeasurable_map_eq
    {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : AEMeasurable f μ) (map_eq : Measure.map f μ = ν) :
    @MeasurePreserving (NullMeasurableSpace α μ) (NullMeasurableSpace β ν)
      (NullMeasurableSpace.instMeasurableSpace (μ := μ))
      (NullMeasurableSpace.instMeasurableSpace (μ := ν)) f
      μ.completion ν.completion := by
  have measurable := measurable_completed_of_aemeasurable_map_eq hf map_eq
  refine ⟨measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable hs]
  have target : @NullMeasurableSet β mβ (s : Set β) (Measure.map f μ) := by
    rw [map_eq]
    exact hs
  calc
    μ.completion (f ⁻¹' s) = μ (f ⁻¹' (s : Set β)) := rfl
    _ = Measure.map f μ (s : Set β) := (Measure.map_apply₀ hf target).symm
    _ = ν (s : Set β) := congrArg (fun m : Measure β => m (s : Set β)) map_eq
    _ = ν.completion s := rfl

end Boltzmann.HardSphere
