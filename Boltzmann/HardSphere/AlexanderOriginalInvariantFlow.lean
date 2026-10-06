module

public import Boltzmann.HardSphere.AlexanderOriginalInvariantCarrier
public import Boltzmann.HardSphere.AlexanderOriginalFlowInjectivity

/-!
# Actual positive-time equivalences on the original invariant carrier

Original source uniqueness, backward uniqueness and actual restart supply
the hypotheses of the integer-past kernel. Its positive maps are the
literal original maps, even at incoming collision states. An inverse
component is chosen only after surjectivity inside the same carrier has
been proved from arbitrarily long actual past.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- The actual original forward map preserves the single past-complete
carrier at every nonnegative time, including collision times. -/
theorem alexanderOriginalFlow_mapsTo_invariantCarrier
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    MapsTo (alexanderOriginalFlow ε T) (alexanderOriginalInvariantCarrier d N ε)
      (alexanderOriginalInvariantCarrier d N ε) :=
  mapsTo_integerPastCore {Z | OriginalDynamicsExistsAt ε Z} (alexanderOriginalFlow ε)
    (alexanderOriginalFlow_add hε) (fun t _ existsPath => existsPath.flow t) T

/-- Actual forward injectivity and arbitrarily long actual past make each
positive-time original map a bijection of the same physical carrier. -/
theorem alexanderOriginalFlow_bijOn_invariantCarrier
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    BijOn (alexanderOriginalFlow ε T) (alexanderOriginalInvariantCarrier d N ε)
      (alexanderOriginalInvariantCarrier d N ε) :=
  bijOn_integerPastCore {Z | OriginalDynamicsExistsAt ε Z} (alexanderOriginalFlow ε)
    (alexanderOriginalFlow_add hε) (fun t _ existsPath => existsPath.flow t)
    (alexanderOriginalFlow_injOn_existsDomain hε) T

/-- The actual original nonnegative-time map on its proved invariant
carrier. The forward component is the literal original flow; only the
inverse uses the already established physical bijection. -/
def alexanderOriginalInvariantEquiv
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalInvariantCarrier d N ε ≃ alexanderOriginalInvariantCarrier d N ε :=
  integerPastCoreEquiv {Z | OriginalDynamicsExistsAt ε Z} (alexanderOriginalFlow ε)
    (alexanderOriginalFlow_add hε) (fun t _ existsPath => existsPath.flow t)
    (alexanderOriginalFlow_injOn_existsDomain hε) T

/-- No new positive-time path is selected by the equivalence packaging. -/
theorem alexanderOriginalInvariantEquiv_apply
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    (alexanderOriginalInvariantEquiv hε T Z : Boltzmann.Configuration d N) =
      alexanderOriginalFlow ε T Z := rfl

/-- The actual core equivalence has the exact initial identity. -/
theorem alexanderOriginalInvariantEquiv_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    alexanderOriginalInvariantEquiv (d := d) (N := N) hε 0 =
      Equiv.refl (alexanderOriginalInvariantCarrier d N ε) :=
  integerPastCoreEquiv_zero {Z | OriginalDynamicsExistsAt ε Z} (alexanderOriginalFlow ε)
    (alexanderOriginalFlow_add hε) (fun t _ existsPath => existsPath.flow t)
    (alexanderOriginalFlow_injOn_existsDomain hε) (alexanderOriginalFlow_zero ε)

/-- Exact source restart induces the nonnegative-time equivalence law. -/
theorem alexanderOriginalInvariantEquiv_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s t : ℝ≥0) :
    alexanderOriginalInvariantEquiv (d := d) (N := N) hε (s + t) =
      (alexanderOriginalInvariantEquiv hε s).trans (alexanderOriginalInvariantEquiv hε t) :=
  integerPastCoreEquiv_add {Z | OriginalDynamicsExistsAt ε Z} (alexanderOriginalFlow ε)
    (alexanderOriginalFlow_add hε) (fun u _ existsPath => existsPath.flow u)
    (alexanderOriginalFlow_injOn_existsDomain hε) s t

end Boltzmann.HardSphere
