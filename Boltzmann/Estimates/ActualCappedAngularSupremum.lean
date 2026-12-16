module

public import Boltzmann.Estimates.ActualWordBoxUniformBound
public import Boltzmann.Molecule.ActualTerminalNamedAngularSource

/-!
# Actual capped remainder: finite time/partner supremum and normal integral

Apply the uniform actual-word producer BEFORE choosing the original
parameters, not pointwise finiteness after them.
The same literal capped compensated input and terminal-named coordinates
appear in the time/partner supremum used by (9.74). The normal measure is
the original unnormalized sphere product, including the empty product.

This is a coarse finite majorant, not the sharp good/bad gain (9.78).
It neither removes the original cap/sector nor supplies physical sequence
coverage, summability over spatial centers, full P6.2 or Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualCappedAngularSupremum

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedUnweightedTrace ActualMixedSelectedTerminalMap
open ActualTerminalNamedAngularSource ActualCappedSectorConsumer
open ActualWordBoxUniformBound
open scoped ENNReal

noncomputable section

/-- The SAME actual capped literal remainder has a finite uniform time/
partner supremum and normal integral for every dyadic tuple. Its bound
is produced internally before choices, angles, presentations and event. -/
theorem exists_actual_capped_angular_supremum_bound {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : data.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    {tree : CutTree data wf} (selection : Selection tree)
    (hd : 0 < d) (he : 0 < ctx.parameters.epsilon) (L : ℝ) (hL : 0 ≤ L) :
    ∃ bound : ℝ≥0∞, bound < ∞ ∧
      ∀ (choices : Choices selection) (orientations : Orientations selection)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d data.incidence)),
      let selected := selectedTerminalComponents selection
      let normals := Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
      let J := fun (n : ↥data.incidence.endEdges → ℕ)
          (omega : ↥selected → HardSphere.CollisionNormal d)
          (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
        let theta := (terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))
        normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
          (cappedSectorLiteralTest ctx data wf full lowest labels initialLinks alpha gamma
            selection choices orientations theta presentations event n L)
      (∀ n omega, (⨆ time, ⨆ velocity, J n omega time velocity) ≤ bound) ∧
      (∀ n, (∫⁻ omega, ⨆ time, ⨆ velocity, J n omega time velocity ∂normals) ≤
        bound * normals Set.univ) ∧
      (⨆ n, ∫⁻ omega, ⨆ time, ⨆ velocity, J n omega time velocity ∂normals) < ∞ := by
  obtain ⟨bound, finite, uniform⟩ := exists_uniform_capped_literal_bound
    ctx data wf full lowest labels initialLinks alpha gamma comparison ell highest layer
    h61 bolConstant horizonTime gradientBound standing horizon selection hd he L hL
  refine ⟨bound, finite, ?_⟩
  intro choices orientations presentations event selected normals J
  have each (n : ↥data.incidence.endEdges → ℕ)
      (omega : ↥selected → HardSphere.CollisionNormal d) :
      (⨆ time, ⨆ velocity, J n omega time velocity) ≤ bound := by
    refine iSup_le (fun time => iSup_le (fun velocity => ?_))
    exact uniform choices orientations
      ((terminalCoordinates selection d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal))))
      presentations event n
  have integrated (n : ↥data.incidence.endEdges → ℕ) :
      (∫⁻ omega, ⨆ time, ⨆ velocity, J n omega time velocity ∂normals) ≤
        bound * normals Set.univ := by
    calc
      _ ≤ ∫⁻ _omega, bound ∂normals := lintegral_mono (each n)
      _ = _ := lintegral_const bound
  have finiteMass : normals Set.univ < ∞ := by
    dsimp only [normals]
    exact measure_lt_top _ _
  exact ⟨each, integrated, (iSup_le integrated).trans_lt
    (ENNReal.mul_lt_top finite finiteMass)⟩

end

end Boltzmann.Estimates.ActualCappedAngularSupremum
