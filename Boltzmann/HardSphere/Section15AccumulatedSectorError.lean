module

public import Boltzmann.HardSphere.Section15LayeredSectorDensity

/-!
# The actual finite accumulated sector error and its bad-mass bound

Source: (4.13)--(4.16) and the fixed-sector step preceding (5.98).
For original paper layer ell=i+1, propagate the ACTUAL single-layer error
through exactly L-(i+1) copies of E(tau), then take the original finite sum.
The existing signed density bundle and literal iterate operator are reused.
No factorial is inserted in this N-particle density.

Integrability comes from actual transport of the prior integrable error;
signed integral preservation and L1 contraction are proved inductively.
The final estimate is twice the sum of the actual previous ordered
densities' masses on their respective physical bad-word domains.

No integral law, arbitrary error field, semigroup premise or molecular
majorant is supplied. The sum is the actual propagated-error construction;
identifying it with a difference at the final time needs separate AE
operator algebra/semigroup work and is not asserted here. Grand-canonical
tails, correlation normalization and equation (3.20) remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15FiniteAELayerDynamics
open MeasureTheory
open scoped NNReal
noncomputable section

variable {d N : ℕ} {parameters : Definition48Parameters} (hd : 0 < d)
  (dynamics : Section15FiniteAELayerDynamics d N parameters)

/-- Exact signed integral preservation through the literal finite E power. -/
theorem iteratedExtendedTransport_integral (count : ℕ)
    (density : Definition48IntegrableSectorDensity d N) :
    (∫ output, definition48IterateOperator (dynamics.extendedTransport hd) count density output) =
      ∫ initial, density initial := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [definition48IterateOperator_succ]
    change (∫ output, section15ExtendedSectorTransport _ _ _ _ _ _ output) = _
    rw [section15ExtendedSectorTransport_integral]
    exact ih

/-- L1 contraction is iterated internally, without a semigroup premise. -/
theorem iteratedExtendedTransport_integral_abs_le (count : ℕ)
    (density : Definition48IntegrableSectorDensity d N) :
    (∫ output, |definition48IterateOperator (dynamics.extendedTransport hd) count density output|) ≤
      ∫ initial, |density initial| := by
  induction count with
  | zero => exact le_rfl
  | succ count ih =>
    rw [definition48IterateOperator_succ]
    change (∫ output, |section15ExtendedSectorTransport _ _ _ _ _ _ output|) ≤ _
    exact (section15ExtendedSectorTransport_integral_abs_le _ _ _ _ _ _).trans ih

/-- The ell=i+1 summand from (4.16), with its ORIGINAL propagation exponent
L-(i+1) and the actual already constructed single-layer density. -/
def propagatedLayerError (input : Definition48IntegrableSectorDensity d N)
    (i : Fin parameters.L) : Definition48IntegrableSectorDensity d N :=
  definition48IterateOperator (dynamics.extendedTransport hd)
    (parameters.L - (i.1 + 1)) (dynamics.layerError hd input i)

/-- Propagated error integrability is inherited from the actual repeated
raw E transports, never supplied as a separate analytic witness. -/
theorem propagatedLayerError_integrable (input : Definition48IntegrableSectorDensity d N)
    (i : Fin parameters.L) : Integrable (fun output => dynamics.propagatedLayerError hd input i output) :=
  (dynamics.propagatedLayerError hd input i).integrable

/-- Every actual propagated signed error has zero integral. -/
theorem propagatedLayerError_integral_zero (input : Definition48IntegrableSectorDensity d N)
    (i : Fin parameters.L) : (∫ output, dynamics.propagatedLayerError hd input i output) = 0 :=
  (dynamics.iteratedExtendedTransport_integral hd (parameters.L - (i.1 + 1))
    (dynamics.layerError hd input i)).trans (dynamics.layerError_integral_zero hd input i)

/-- The unchanged source coefficient 2 controls each propagated term by
the bad-domain mass of EXACTLY its previous actual ordered density. -/
theorem propagatedLayerError_integral_abs_le_badMass
    (input : Definition48IntegrableSectorDensity d N) (i : Fin parameters.L) :
    (∫ output, |dynamics.propagatedLayerError hd input i output|) ≤
      2 * ∫ initial in dynamics.layerBadDomain i,
        |dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i) initial| :=
  (dynamics.iteratedExtendedTransport_integral_abs_le hd (parameters.L - (i.1 + 1))
    (dynamics.layerError hd input i)).trans (dynamics.layerError_integral_abs_le_badMass hd input i)

/-- The actual finite sector sum from (4.16), not an arbitrary error field.
Every summand is the literal E power of the actual layer error. -/
def accumulatedSectorError (input : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N where
  toFun output := ∑ i : Fin parameters.L, dynamics.propagatedLayerError hd input i output
  integrable := integrable_finsetSum Finset.univ fun i _ =>
    (dynamics.propagatedLayerError hd input i).integrable

/-- The original finite layer-sum formula holds pointwise by construction. -/
theorem accumulatedSectorError_apply (input : Definition48IntegrableSectorDensity d N)
    (output : Configuration d N) :
    dynamics.accumulatedSectorError hd input output =
      ∑ i : Fin parameters.L, dynamics.propagatedLayerError hd input i output := rfl

/-- Finite actual transport summation derives sector-error integrability. -/
theorem accumulatedSectorError_integrable (input : Definition48IntegrableSectorDensity d N) :
    Integrable (fun output => dynamics.accumulatedSectorError hd input output) :=
  (dynamics.accumulatedSectorError hd input).integrable

/-- The true accumulated signed sector error has zero integral. -/
theorem accumulatedSectorError_integral_zero (input : Definition48IntegrableSectorDensity d N) :
    (∫ output, dynamics.accumulatedSectorError hd input output) = 0 := by
  simp only [accumulatedSectorError_apply]
  rw [integral_finsetSum Finset.univ (fun i _ => (dynamics.propagatedLayerError hd input i).integrable)]
  simp only [dynamics.propagatedLayerError_integral_zero hd input, Finset.sum_const_zero]

/-- The genuine fixed-N estimate before grand-canonical tails in (5.98):
the ORIGINAL coefficient 2 and original positive-layer order are retained.
There is no particle factorial and no molecular (3.20) hypothesis. -/
theorem accumulatedSectorError_integral_abs_le_badMass
    (input : Definition48IntegrableSectorDensity d N) :
    (∫ output, |dynamics.accumulatedSectorError hd input output|) ≤
      2 * ∑ i : Fin parameters.L,
        ∫ initial in dynamics.layerBadDomain i,
          |dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i) initial| := by
  calc
    _ ≤ ∫ output, ∑ i : Fin parameters.L, |dynamics.propagatedLayerError hd input i output| := by
      apply integral_mono (dynamics.accumulatedSectorError hd input).integrable.abs
        (integrable_finsetSum Finset.univ (fun i _ =>
          (dynamics.propagatedLayerError hd input i).integrable.abs))
      intro output
      exact Finset.abs_sum_le_sum_abs
        (fun i : Fin parameters.L => dynamics.propagatedLayerError hd input i output) Finset.univ
    _ = ∑ i : Fin parameters.L, ∫ output, |dynamics.propagatedLayerError hd input i output| :=
      integral_finsetSum Finset.univ (fun i _ => (dynamics.propagatedLayerError hd input i).integrable.abs)
    _ ≤ ∑ i : Fin parameters.L, 2 * ∫ initial in dynamics.layerBadDomain i,
        |dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i) initial| :=
      Finset.sum_le_sum (fun i _ => dynamics.propagatedLayerError_integral_abs_le_badMass hd input i)
    _ = _ := (Finset.mul_sum _ _ _).symm

end
end Boltzmann.HardSphere.Section15FiniteAELayerDynamics
