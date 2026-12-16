module

public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The actual singleton-selected velocity coordinates preserve volume

The P9.9 output name is retained exactly. On a singleton of the actual
CutTree terminal carrier, its tagged scalar coordinates are a permutation
of the coordinates of one Velocity d. The resulting map is a genuine
linear isometry equivalence, not a supplied volume or coordinate premise.
Consequently the same measurable Y pulls back with exactly the same volume.
The dimension may be zero; no extra terminal or angular coordinates occur.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SingletonVelocityCoordinates

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder

noncomputable section

private def singletonIndexEquiv
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ) :
    Fin d ≃ Fin d × ↥({terminal} : Finset (TerminalComponent tree)) where
  toFun i := (i, ⟨terminal, Finset.mem_singleton_self terminal⟩)
  invFun i := i.1
  left_inv _ := rfl
  right_inv i := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (Finset.mem_singleton.mp i.2.property).symm

/-- The actual singleton P9.9 coordinate map is a linear isometry equivalence,
with the original finite output name, even in dimension zero. -/
def singletonVelocityEquiv
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)
    (outputName : Fin d × ↥({terminal} : Finset (TerminalComponent tree)) ≃
      Fin (d * ({terminal} : Finset (TerminalComponent tree)).card)) :
    Velocity d ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d * ({terminal} : Finset (TerminalComponent tree)).card)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((singletonIndexEquiv tree terminal d).trans outputName)

/-- Literal coordinate readback, with no change to the chosen output name. -/
theorem singletonVelocityEquiv_apply
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)
    (outputName : Fin d × ↥({terminal} : Finset (TerminalComponent tree)) ≃
      Fin (d * ({terminal} : Finset (TerminalComponent tree)).card))
    (v : Velocity d) :
    singletonVelocityEquiv tree terminal d outputName v =
      WithLp.toLp 2 (fun i => v (outputName.symm i).1) := rfl

/-- Measurability of the literal singleton-selected output velocity. -/
theorem measurable_singletonVelocityCoordinates
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)
    (outputName : Fin d × ↥({terminal} : Finset (TerminalComponent tree)) ≃
      Fin (d * ({terminal} : Finset (TerminalComponent tree)).card)) :
    Measurable (fun v : Velocity d =>
      WithLp.toLp 2 (fun i => v (outputName.symm i).1)) :=
  (singletonVelocityEquiv tree terminal d outputName).continuous.measurable

/-- The source is the native Velocity d volume and the target is the exact
finite-output Euclidean volume, with scalar one. -/
theorem measurePreserving_singletonVelocityCoordinates
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)
    (outputName : Fin d × ↥({terminal} : Finset (TerminalComponent tree)) ≃
      Fin (d * ({terminal} : Finset (TerminalComponent tree)).card)) :
    MeasurePreserving (fun v : Velocity d =>
      WithLp.toLp 2 (fun i => v (outputName.symm i).1)) volume volume :=
  (singletonVelocityEquiv tree terminal d outputName).measurePreserving

/-- A measurable P9.9 output set becomes a measurable native-velocity set
without changing its volume or its numerical bound. -/
theorem measurableSet_and_volume_singletonVelocity_preimage
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)
    (outputName : Fin d × ↥({terminal} : Finset (TerminalComponent tree)) ≃
      Fin (d * ({terminal} : Finset (TerminalComponent tree)).card))
    (Y : Set (EuclideanSpace ℝ
      (Fin (d * ({terminal} : Finset (TerminalComponent tree)).card))))
    (measurableY : MeasurableSet Y) :
    MeasurableSet ((fun v : Velocity d =>
      WithLp.toLp 2 (fun i => v (outputName.symm i).1)) ⁻¹' Y) ∧
      volume ((fun v : Velocity d =>
        WithLp.toLp 2 (fun i => v (outputName.symm i).1)) ⁻¹' Y) = volume Y :=
  ⟨measurableY.preimage
      (measurable_singletonVelocityCoordinates tree terminal d outputName),
    (measurePreserving_singletonVelocityCoordinates tree terminal d outputName).measure_preimage
      measurableY.nullMeasurableSet⟩

end

end Boltzmann.Molecule.SingletonVelocityCoordinates
