module

public import Boltzmann.HardSphere.AlexanderOneCollisionInverse
public import Boltzmann.HardSphere.AlexanderCollisionTimeDifferential
public import Boltzmann.HardSphere.AlexanderSaltationDeterminant
public import Boltzmann.HardSphere.AlexanderBlockDeterminant

/-!
# The actual one-collision Jacobian

The position and velocity coordinates are separated only by a continuous
linear equivalence. After removing the fixed free-flight shears at the
base point, the derivative has two copies of the physical reflection on
its diagonal. The lower-left curvature block is unrestricted. In
particular, the contact time and collision normal are differentiated;
they are not treated as fixed parameters.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped InnerProductSpace
open Boltzmann.Kinetic

noncomputable section

private abbrev Spatial (d N : ℕ) := Fin N → Boltzmann.Position d

private def positionProjection (d N : ℕ) :
    Boltzmann.Configuration d N →L[ℝ] Spatial d N :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj k)

private def velocityProjection (d N : ℕ) :
    Boltzmann.Configuration d N →L[ℝ] Spatial d N :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj k)

private def relativeProjection {d N : ℕ} (i j : Fin N) :
    Spatial d N →L[ℝ] Boltzmann.Position d :=
  (ContinuousLinearMap.proj i : Spatial d N →L[ℝ] Boltzmann.Position d) -
    ContinuousLinearMap.proj j

private def normalLift {d N : ℕ} (i j : Fin N) :
    Boltzmann.Position d →L[ℝ] Spatial d N :=
  ContinuousLinearMap.pi fun k =>
    if k = i then ContinuousLinearMap.id ℝ _
    else if k = j then -(ContinuousLinearMap.id ℝ _)
    else 0

private def normalFunctional {d N : ℕ} (i j : Fin N) (omega : Boltzmann.Position d) :
    Spatial d N →L[ℝ] ℝ :=
  (innerSL ℝ omega).comp (relativeProjection i j)

private def spatialReflection {d N : ℕ} (i j : Fin N) (omega : Boltzmann.Position d) :
    Spatial d N →L[ℝ] Spatial d N :=
  ContinuousLinearMap.id ℝ _ - (normalFunctional i j omega).smulRight (normalLift i j omega)

private theorem normalFunctional_normalLift {d N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Position d) (hunit : ‖omega‖ = 1) :
    normalFunctional i j omega (normalLift i j omega) = 2 := by
  norm_num [normalFunctional, relativeProjection, normalLift, Ne.symm hij, hunit]

private theorem spatialReflection_det {d N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Position d) (hunit : ‖omega‖ = 1) :
    LinearMap.det (spatialReflection i j omega).toLinearMap = -1 := by
  have h := det_id_add_smulRight (-(normalFunctional i j omega).toLinearMap)
    (normalLift i j omega)
  have he : (spatialReflection i j omega).toLinearMap =
      LinearMap.id + (-(normalFunctional i j omega).toLinearMap).smulRight
        (normalLift i j omega) := by
    ext p k
    simp [spatialReflection, sub_eq_add_neg]
  rw [he, h]
  simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
  rw [normalFunctional_normalLift i j hij omega hunit]
  norm_num

private def outgoingVelocity {d N : ℕ} (epsilon : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) : Spatial d N :=
  velocityProjection d N Z -
    collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z) •
      normalLift i j (oneCollisionNormal epsilon i j Z)

private theorem branch_coordinate_identity {d N : ℕ} (epsilon t : ℝ) (i j : Fin N)
    (hij : i ≠ j) (Z : Boltzmann.Configuration d N) :
    positionProjection d N (oneCollisionBranch epsilon t i j Z) =
      positionProjection d N Z + oneCollisionTime epsilon i j Z • velocityProjection d N Z +
        (t - oneCollisionTime epsilon i j Z) • outgoingVelocity epsilon i j Z ∧
    velocityProjection d N (oneCollisionBranch epsilon t i j Z) =
      outgoingVelocity epsilon i j Z := by
  constructor <;> ext k
  all_goals
    by_cases hki : k = i
    · subst k
      simp [positionProjection, velocityProjection, oneCollisionBranch, outgoingVelocity,
        normalLift, freeTransport, phaseCollisionMap, postVelocity, Boltzmann.position,
        Boltzmann.velocity]
    · by_cases hkj : k = j
      · subst k
        simp [positionProjection, velocityProjection, oneCollisionBranch, outgoingVelocity,
          normalLift, freeTransport, phaseCollisionMap, postPartnerVelocity,
          Boltzmann.position, Boltzmann.velocity, Ne.symm hij, sub_eq_add_neg]
      · simp [positionProjection, velocityProjection, oneCollisionBranch, outgoingVelocity,
          normalLift, freeTransport, hki, hkj, sub_smul]

set_option maxHeartbeats 800000 in
private theorem outgoingVelocity_hasFDerivAt {d N : ℕ} {epsilon t : ℝ}
    (i j : Fin N) (Z : Boltzmann.Configuration d N)
    (hZ : Z ∈ oneCollisionDomain epsilon t i j) :
    HasFDerivAt (outgoingVelocity epsilon i j)
      (velocityProjection d N -
        (collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z) •
          (normalLift i j).comp (fderiv ℝ (oneCollisionNormal epsilon i j) Z) +
        (((innerSL ℝ (oneCollisionNormal epsilon i j Z)).comp
            ((relativeProjection i j).comp (velocityProjection d N))) +
          ((innerSL ℝ (oneCollisionRelativeVelocity i j Z)).comp
            (fderiv ℝ (oneCollisionNormal epsilon i j) Z))).smulRight
          (normalLift i j (oneCollisionNormal epsilon i j Z)))) Z := by
  have hn := ((contDiffAt_oneCollisionNormal epsilon i j Z (ne_of_gt hZ.1)
    (ne_of_gt hZ.2.1)).differentiableAt (by simp)).hasFDerivAt
  have hu := ((relativeProjection i j).comp (velocityProjection d N)).hasFDerivAt (x := Z)
  have hc := hu.inner ℝ hn
  have hk := (velocityProjection d N).hasFDerivAt.sub
    (hc.smul ((normalLift i j).hasFDerivAt.comp Z hn))
  apply hk.congr_fderiv
  apply ContinuousLinearMap.ext
  intro delta
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, Function.comp_apply]
  let omega := oneCollisionNormal epsilon i j Z
  let eta := fderiv ℝ (oneCollisionNormal epsilon i j) Z delta
  let u := oneCollisionRelativeVelocity i j Z
  let w := oneCollisionRelativeVelocity i j delta
  change velocityProjection d N delta -
      (inner ℝ u omega • normalLift i j eta +
        (inner ℝ u eta + inner ℝ w omega) • normalLift i j omega) =
    velocityProjection d N delta -
      (inner ℝ u omega • normalLift i j eta +
        (inner ℝ omega w + inner ℝ u eta) • normalLift i j omega)
  rw [real_inner_comm omega w]
  module

private theorem branch_fderiv_coordinates {d N : ℕ} {epsilon t : ℝ}
    (i j : Fin N) (hij : i ≠ j) (Z delta : Boltzmann.Configuration d N)
    (hZ : Z ∈ oneCollisionDomain epsilon t i j) :
    positionProjection d N (fderiv ℝ (oneCollisionBranch epsilon t i j) Z delta) =
      positionProjection d N delta + oneCollisionTime epsilon i j Z •
        velocityProjection d N delta +
      (t - oneCollisionTime epsilon i j Z) •
        fderiv ℝ (outgoingVelocity epsilon i j) Z delta +
      fderiv ℝ (oneCollisionTime epsilon i j) Z delta •
        (velocityProjection d N Z - outgoingVelocity epsilon i j Z) ∧
    velocityProjection d N (fderiv ℝ (oneCollisionBranch epsilon t i j) Z delta) =
      fderiv ℝ (outgoingVelocity epsilon i j) Z delta := by
  have ht := ((contDiffAt_oneCollisionTime epsilon i j Z (ne_of_gt hZ.1)
    (ne_of_gt hZ.2.1)).differentiableAt (by simp)).hasFDerivAt
  have hk := (outgoingVelocity_hasFDerivAt i j Z hZ).differentiableAt.hasFDerivAt
  have hf := (((contDiffOn_oneCollisionBranch epsilon t i j) Z hZ).contDiffAt
    ((isOpen_oneCollisionDomain epsilon t i j).mem_nhds hZ)).differentiableAt (by simp)
  have hp := (positionProjection d N).hasFDerivAt.comp Z hf.hasFDerivAt
  have hv := (velocityProjection d N).hasFDerivAt.comp Z hf.hasFDerivAt
  have hpe : (fun W => positionProjection d N (oneCollisionBranch epsilon t i j W)) =
      (fun W => positionProjection d N W + oneCollisionTime epsilon i j W •
        velocityProjection d N W +
          (t - oneCollisionTime epsilon i j W) • outgoingVelocity epsilon i j W) :=
    funext fun W => (branch_coordinate_identity epsilon t i j hij W).1
  have hve : (fun W => velocityProjection d N (oneCollisionBranch epsilon t i j W)) =
      outgoingVelocity epsilon i j :=
    funext fun W => (branch_coordinate_identity epsilon t i j hij W).2
  simp only [Function.comp_def] at hp hv
  rw [hpe] at hp
  rw [hve] at hv
  have hr := ((positionProjection d N).hasFDerivAt.add
    (ht.smul (velocityProjection d N).hasFDerivAt)).add
      (((hasFDerivAt_const t Z).sub ht).smul hk)
  constructor
  · have he := congrArg (fun L : Boltzmann.Configuration d N →L[ℝ] Spatial d N => L delta)
      (hp.unique hr)
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      sub_apply, zero_apply, Pi.sub_apply] at he
    rw [he]
    module
  · exact congrArg (fun L : Boltzmann.Configuration d N →L[ℝ] Spatial d N => L delta)
      (hv.unique hk)

private def configurationSplit (d N : ℕ) :
    Boltzmann.Configuration d N ≃L[ℝ] Spatial d N × Spatial d N where
  toFun Z := (fun k => (Z k).1, fun k => (Z k).2)
  invFun pv := fun k => (pv.1 k, pv.2 k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def flightShear (d N : ℕ) (s : ℝ) :
    (Spatial d N × Spatial d N) →ₗ[ℝ] (Spatial d N × Spatial d N) where
  toFun pv := (pv.1 + s • pv.2, pv.2)
  map_add' _ _ := by ext <;> simp [smul_add]; abel
  map_smul' _ _ := by ext <;> simp [smul_add, smul_smul, mul_comm]

private theorem flightShear_det (d N : ℕ) (s : ℝ) :
    LinearMap.det (flightShear d N s) = 1 := by
  rw [det_productMap_of_upper_triangular (flightShear d N s) LinearMap.id LinearMap.id
    (fun _ _ => rfl) (fun p => by simp [flightShear])]
  simp

private theorem time_derivative_mul_coefficient {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (Z delta : Boltzmann.Configuration d N)
    (hZ : Z ∈ oneCollisionDomain epsilon t i j) :
    fderiv ℝ (oneCollisionTime epsilon i j) Z delta *
      collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z) =
    -normalFunctional i j (oneCollisionNormal epsilon i j Z)
      (positionProjection d N delta +
        oneCollisionTime epsilon i j Z • velocityProjection d N delta) := by
  rw [fderiv_oneCollisionTime_apply hepsilon i j Z delta hZ]
  have hc := (oneCollisionDomain_precollisional hepsilon i j Z hZ).2.ne
  rw [div_mul_cancel₀ _ hc]
  have hr : relativeProjection i j (positionProjection d N delta +
        oneCollisionTime epsilon i j Z • velocityProjection d N delta) =
      oneCollisionRelativePosition i j delta + oneCollisionTime epsilon i j Z •
        oneCollisionRelativeVelocity i j delta := by
    rw [map_add, map_smul]
    rfl
  change -inner ℝ (oneCollisionNormal epsilon i j Z)
      (oneCollisionRelativePosition i j delta + oneCollisionTime epsilon i j Z •
        oneCollisionRelativeVelocity i j delta) =
    -inner ℝ (oneCollisionNormal epsilon i j Z) (relativeProjection i j
      (positionProjection d N delta + oneCollisionTime epsilon i j Z •
        velocityProjection d N delta))
  rw [hr]

private theorem corrected_position_eq {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (hij : i ≠ j)
    (Z delta : Boltzmann.Configuration d N)
    (hZ : Z ∈ oneCollisionDomain epsilon t i j) :
    positionProjection d N (fderiv ℝ (oneCollisionBranch epsilon t i j) Z delta) -
      (t - oneCollisionTime epsilon i j Z) •
        velocityProjection d N (fderiv ℝ (oneCollisionBranch epsilon t i j) Z delta) =
    spatialReflection i j (oneCollisionNormal epsilon i j Z)
      (positionProjection d N delta +
        oneCollisionTime epsilon i j Z • velocityProjection d N delta) := by
  rw [(branch_fderiv_coordinates i j hij Z delta hZ).1,
    (branch_fderiv_coordinates i j hij Z delta hZ).2]
  have ht := time_derivative_mul_coefficient hepsilon i j Z delta hZ
  simp only [outgoingVelocity, spatialReflection, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
  rw [show velocityProjection d N Z -
      (velocityProjection d N Z -
        collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z) •
          normalLift i j (oneCollisionNormal epsilon i j Z)) =
      collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z) •
        normalLift i j (oneCollisionNormal epsilon i j Z) by module]
  rw [smul_smul, ht]
  module

private theorem normal_derivative_zero_of_flight_zero {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (Z delta : Boltzmann.Configuration d N)
    (hZ : Z ∈ oneCollisionDomain epsilon t i j)
    (hflight : positionProjection d N delta +
      oneCollisionTime epsilon i j Z • velocityProjection d N delta = 0) :
    fderiv ℝ (oneCollisionNormal epsilon i j) Z delta = 0 := by
  have hc := (oneCollisionDomain_precollisional hepsilon i j Z hZ).2.ne
  have ht := time_derivative_mul_coefficient hepsilon i j Z delta hZ
  rw [hflight, map_zero, neg_zero] at ht
  have htzero := (mul_eq_zero.mp ht).resolve_right hc
  rw [fderiv_oneCollisionNormal_apply i j Z delta hZ, htzero, zero_smul, add_zero]
  have hrelative := congrArg (relativeProjection i j) hflight
  have hr : oneCollisionRelativePosition i j delta +
      oneCollisionTime epsilon i j Z • oneCollisionRelativeVelocity i j delta = 0 := by
    rw [map_add, map_smul, map_zero] at hrelative
    exact hrelative
  rw [hr, smul_zero]

private theorem outgoing_derivative_of_flight_zero {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (Z delta : Boltzmann.Configuration d N)
    (hZ : Z ∈ oneCollisionDomain epsilon t i j)
    (hflight : positionProjection d N delta +
      oneCollisionTime epsilon i j Z • velocityProjection d N delta = 0) :
    fderiv ℝ (outgoingVelocity epsilon i j) Z delta =
      spatialReflection i j (oneCollisionNormal epsilon i j Z)
        (velocityProjection d N delta) := by
  rw [(outgoingVelocity_hasFDerivAt i j Z hZ).fderiv]
  simp only [sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  rw [normal_derivative_zero_of_flight_zero hepsilon i j Z delta hZ hflight]
  simp only [map_zero, smul_zero, zero_add, add_zero]
  rfl

private def correctedDerivative {d N : ℕ} (epsilon t : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) :
    (Spatial d N × Spatial d N) →ₗ[ℝ] (Spatial d N × Spatial d N) :=
  (flightShear d N (-(t - oneCollisionTime epsilon i j Z))).comp
    (((configurationSplit d N).toLinearEquiv.toLinearMap.comp
      ((fderiv ℝ (oneCollisionBranch epsilon t i j) Z).toLinearMap.comp
        (configurationSplit d N).symm.toLinearEquiv.toLinearMap)).comp
      (flightShear d N (-oneCollisionTime epsilon i j Z)))

private theorem correctedDerivative_first {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (hij : i ≠ j)
    (Z : Boltzmann.Configuration d N) (hZ : Z ∈ oneCollisionDomain epsilon t i j)
    (p v : Spatial d N) :
    (correctedDerivative epsilon t i j Z (p, v)).1 =
      spatialReflection i j (oneCollisionNormal epsilon i j Z) p := by
  let delta := (configurationSplit d N).symm (p - oneCollisionTime epsilon i j Z • v, v)
  have he := corrected_position_eq hepsilon i j hij Z delta hZ
  have hflight : positionProjection d N delta +
      oneCollisionTime epsilon i j Z • velocityProjection d N delta = p := by
    change (p - oneCollisionTime epsilon i j Z • v) +
      oneCollisionTime epsilon i j Z • v = p
    module
  rw [hflight] at he
  convert he using 1
  simp only [correctedDerivative, LinearMap.comp_apply, flightShear,
    LinearMap.coe_mk, AddHom.coe_mk, configurationSplit,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe,
    neg_smul, sub_eq_add_neg]
  rfl

private theorem correctedDerivative_second_vertical {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (hij : i ≠ j)
    (Z : Boltzmann.Configuration d N) (hZ : Z ∈ oneCollisionDomain epsilon t i j)
    (v : Spatial d N) :
    (correctedDerivative epsilon t i j Z (0, v)).2 =
      spatialReflection i j (oneCollisionNormal epsilon i j Z) v := by
  let delta := (configurationSplit d N).symm (-oneCollisionTime epsilon i j Z • v, v)
  have hflight : positionProjection d N delta +
      oneCollisionTime epsilon i j Z • velocityProjection d N delta = 0 := by
    change (-oneCollisionTime epsilon i j Z) • v +
      oneCollisionTime epsilon i j Z • v = 0
    module
  have he := (branch_fderiv_coordinates i j hij Z delta hZ).2.trans
    (outgoing_derivative_of_flight_zero hepsilon i j Z delta hZ hflight)
  have hvdelta : velocityProjection d N delta = v := rfl
  rw [hvdelta] at he
  convert he using 1
  simp only [correctedDerivative, LinearMap.comp_apply, flightShear,
    LinearMap.coe_mk, AddHom.coe_mk, configurationSplit,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, zero_add]
  rfl

/-- The actual fixed-time one-collision branch has Jacobian determinant
`+1` on its exact positive-discriminant, strictly interior collision-time
domain. Both the contact-time and normal derivatives are included. -/
theorem det_fderiv_oneCollisionBranch {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (hij : i ≠ j)
    (Z : Boltzmann.Configuration d N) (hZ : Z ∈ oneCollisionDomain epsilon t i j) :
    LinearMap.det (fderiv ℝ (oneCollisionBranch epsilon t i j) Z).toLinearMap = 1 := by
  have hunit := (oneCollisionDomain_precollisional hepsilon i j Z hZ).1.1.2
  have hd := det_productMap_of_lower_triangular (correctedDerivative epsilon t i j Z)
    (spatialReflection i j (oneCollisionNormal epsilon i j Z)).toLinearMap
    (spatialReflection i j (oneCollisionNormal epsilon i j Z)).toLinearMap
    (correctedDerivative_first hepsilon i j hij Z hZ)
    (correctedDerivative_second_vertical hepsilon i j hij Z hZ)
  rw [spatialReflection_det i j hij _ hunit] at hd
  have hcorr : LinearMap.det (correctedDerivative epsilon t i j Z) =
      LinearMap.det (fderiv ℝ (oneCollisionBranch epsilon t i j) Z).toLinearMap := by
    unfold correctedDerivative
    rw [LinearMap.det_comp, LinearMap.det_comp, flightShear_det, flightShear_det,
      one_mul, mul_one]
    exact LinearMap.det_conj
      (fderiv ℝ (oneCollisionBranch epsilon t i j) Z).toLinearMap
      (configurationSplit d N).toLinearEquiv
  rw [hcorr] at hd
  norm_num at hd
  exact hd

end

end Boltzmann.HardSphere
