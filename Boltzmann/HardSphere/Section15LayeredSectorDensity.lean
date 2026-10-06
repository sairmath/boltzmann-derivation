module

public import Boltzmann.HardSphere.Section15SectorTransport

/-!
# Actual ordered sector densities and their single-layer physical error

Source: Definition 4.8 and (4.13)--(4.14). The original parameter/index
types and Definition48IntegrableSectorDensity are reused. Only actual
AE-selected certificates and their finite histories are supplied. There
is no integral-preservation field, truncation oracle, arbitrary error
function or grand-canonical dynamics package.

The existing ordered recursion applies layer ell+1 AFTER layers 1,...,ell.
The error is defined to be E applied to that exact previous density minus
the next actual causal density. Its integrability, zero signed integral
and physical bad-input-mass estimate are derived. No factorial is inserted
in the sector density, and no correlation, semigroup telescope or (3.20)
molecular majorant is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory Section15
open scoped NNReal
noncomputable section

/-- Only genuine AE certificate selections and finite histories, in the
original parameter package. All transport/integral/error laws are derived. -/
structure Section15FiniteAELayerDynamics (d N : ℕ) (parameters : Definition48Parameters) where
  extended : ModifiedDynamicsAERealization parameters.epsilon
    (extendedGoverningProperty d N parameters.epsilon)
  extendedFinite : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo parameters.epsilon (extended.certificate initial outside).trajectory query).Finite
  causal : ∀ ell : Definition48PositiveLayerIndex parameters.L,
    ModifiedDynamicsAERealization (d := d) (N := N) parameters.epsilon
      (section15CausalHistoryGoverning .particleLineCount (parameters.Lambda ell) parameters.Gamma)
  causalFinite : ∀ ell initial (outside : initial ∉ (causal ell).exceptional) (query : ℝ≥0),
    (collisionTimesUpTo parameters.epsilon ((causal ell).certificate initial outside).trajectory query).Finite

namespace Section15FiniteAELayerDynamics

variable {d N : ℕ} {parameters : Definition48Parameters} (hd : 0 < d)
  (dynamics : Section15FiniteAELayerDynamics d N parameters)

/-- Actual E(tau) on the SAME original density bundle. -/
def extendedTransport (density : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N :=
  section15ExtendedSectorTransport hd parameters.epsilon_positive dynamics.extended
    dynamics.extendedFinite parameters.tau density

/-- Actual layer-ell causal T(tau), with the literal Lambda_ell and Gamma. -/
def causalTransport (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N) : Definition48IntegrableSectorDensity d N :=
  section15CausalSectorTransport hd parameters.epsilon_positive .particleLineCount
    (parameters.Lambda ell) parameters.Gamma (dynamics.causal ell) (dynamics.causalFinite ell)
    parameters.tau density

/-- The genuine increasing-time ordered product from (4.14), with the
larger layer number acting on the left. No normalization is added. -/
def orderedDensity (input : Definition48IntegrableSectorDensity d N)
    (ell : Definition48LayerIndex parameters.L) : Definition48IntegrableSectorDensity d N :=
  definition48ApplyOrderedLayers (dynamics.causalTransport hd) ell input

theorem orderedDensity_zero (input : Definition48IntegrableSectorDensity d N) :
    dynamics.orderedDensity hd input ⟨0, Nat.zero_lt_succ parameters.L⟩ = input := rfl

/-- Definitional (4.14) order, not a commutation or semigroup assertion. -/
theorem orderedDensity_succ (input : Definition48IntegrableSectorDensity d N) (i : Fin parameters.L) :
    dynamics.orderedDensity hd input ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ =
      dynamics.causalTransport hd (definition48PositiveLayerOfFin i)
        (dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i)) := rfl

/-- Integral preservation is proved for the actual finite ordered product. -/
theorem orderedDensity_integral (input : Definition48IntegrableSectorDensity d N)
    (ell : Definition48LayerIndex parameters.L) :
    (∫ output, dynamics.orderedDensity hd input ell output) = ∫ initial, input initial := by
  have aux : ∀ n (bound : n ≤ parameters.L),
      (∫ output, definition48ApplyOrderedLayersAux (dynamics.causalTransport hd) n bound input output) =
        ∫ initial, input initial := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro bound
      rw [definition48ApplyOrderedLayersAux_succ]
      change (∫ output, section15CausalSectorTransport _ _ _ _ _ _ _ _ _ output) = _
      rw [section15CausalSectorTransport_integral]
      exact ih _
  exact aux ell.1 (Nat.le_of_lt_succ ell.isLt)

/-- Each actual layer contracts L1, hence so does the original ordered product. -/
theorem orderedDensity_integral_abs_le (input : Definition48IntegrableSectorDensity d N)
    (ell : Definition48LayerIndex parameters.L) :
    (∫ output, |dynamics.orderedDensity hd input ell output|) ≤ ∫ initial, |input initial| := by
  have aux : ∀ n (bound : n ≤ parameters.L),
      (∫ output, |definition48ApplyOrderedLayersAux (dynamics.causalTransport hd) n bound input output|) ≤
        ∫ initial, |input initial| := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro bound
      rw [definition48ApplyOrderedLayersAux_succ]
      change (∫ output, |section15CausalSectorTransport _ _ _ _ _ _ _ _ _ output|) ≤ _
      exact (section15CausalSectorTransport_integral_abs_le _ _ _ _ _ _ _ _ _).trans (ih _)
  exact aux ell.1 (Nat.le_of_lt_succ ell.isLt)

/-- The actual single-layer error E(previous product) minus current output,
not a supplied error-function field. Integrability follows by subtraction. -/
def layerError (input : Definition48IntegrableSectorDensity d N) (i : Fin parameters.L) :
    Definition48IntegrableSectorDensity d N :=
  definition48DensitySub
    (dynamics.extendedTransport hd
      (dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i)))
    (dynamics.orderedDensity hd input ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Its literal pointwise formula uses the SAME previous density in both
original physical preimage fibers. No AE bundle equality is used. -/
theorem layerError_apply (input : Definition48IntegrableSectorDensity d N)
    (i : Fin parameters.L) (output : Configuration d N) :
    dynamics.layerError hd input i output =
      (∑' initial : {initial // dynamics.extended.flowMap parameters.tau initial = output},
        dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i) initial.1) -
      ∑' initial : {initial // (dynamics.causal (definition48PositiveLayerOfFin i)).flowMap
          parameters.tau initial = output},
        dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i) initial.1 := rfl

/-- The true signed layer error has zero integral, without any sign claim. -/
theorem layerError_integral_zero (input : Definition48IntegrableSectorDensity d N)
    (i : Fin parameters.L) : (∫ output, dynamics.layerError hd input i output) = 0 := by
  change (∫ output, (dynamics.extendedTransport hd
    (dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i))) output -
      dynamics.orderedDensity hd input ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ output) = 0
  rw [integral_sub (dynamics.extendedTransport hd _).integrable
    (dynamics.orderedDensity hd input _).integrable]
  change (∫ output, section15ExtendedSectorTransport _ _ _ _ _ _ output) - _ = 0
  rw [section15ExtendedSectorTransport_integral, dynamics.orderedDensity_integral,
    dynamics.orderedDensity_integral, sub_self]

/-- The constructed measurable physical bad source for paper layer i+1. -/
def layerBadDomain (_dynamics : Section15FiniteAELayerDynamics d N parameters)
    (i : Fin parameters.L) : Set (Configuration d N) :=
  section15PhysicalBadWordSource parameters.epsilon_positive (section15PhysicalSectorLabels N)
    (parameters.Lambda (definition48PositiveLayerOfFin i)) parameters.Gamma (parameters.tau : ℝ)

theorem layerBadDomain_measurable (i : Fin parameters.L) :
    MeasurableSet (dynamics.layerBadDomain i) :=
  measurableSet_section15PhysicalBadWordSource parameters.epsilon_positive (section15PhysicalSectorLabels N)
    (parameters.Lambda (definition48PositiveLayerOfFin i)) parameters.Gamma (parameters.tau : ℝ)

/-- The single-layer (4.13) error is bounded by the actual bad-domain mass
of EXACTLY the previous ordered density, not an independently supplied input. -/
theorem layerError_integral_abs_le_badMass (input : Definition48IntegrableSectorDensity d N)
    (i : Fin parameters.L) :
    (∫ output, |dynamics.layerError hd input i output|) ≤
      2 * ∫ initial in dynamics.layerBadDomain i,
        |dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i) initial| := by
  simp only [layerError_apply, layerBadDomain]
  exact (dynamics.causal (definition48PositiveLayerOfFin i)).section15_integral_abs_extended_sub_causal_le_physicalBadWord
      (M := section15PhysicalSectorCarrier N) hd parameters.epsilon_positive
      (parameters.Lambda (definition48PositiveLayerOfFin i)) parameters.Gamma
      (dynamics.causalFinite (definition48PositiveLayerOfFin i)) dynamics.extended dynamics.extendedFinite
      parameters.tau (section15PhysicalSectorLabels N)
      (dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i))
      (dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i)).integrable

end Section15FiniteAELayerDynamics
end
end Boltzmann.HardSphere
