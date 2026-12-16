module

public import Boltzmann.HardSphere.CollisionMeasure
public import Boltzmann.Molecule.Incidence
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The homogeneous space of compatible selected velocity assignments


An assignment gives a velocity to each literal edge of one finite carrier.
The H/R/G and selected bottom/top maps name those edges; they need not be
injective. Fixed-end velocities remain variables, not affine constants.
The route and selected normals are fixed before choosing an assignment.

The space is the intersection of two concrete linear kernels. The first
imposes each routed R velocity's exact H/G readback. The second imposes
the fixed-normal collision equations at each selected C pair and the two
serial copies at each selected O pair. It uses the existing hard-sphere
collisionLinearMap, not a supplied linearity or energy certificate.
Consequently zero, addition and real scalar multiplication preserve all
constraints. Unit normals are needed for later energy conservation, not
for these homogeneous equations or finite-dimensionality.

Canonical linear coordinate readings extract F, G or any other named
carrier from the SAME compatible assignment. All dimensions and empty
carriers are retained. No unselected O laws, normals at other atoms,
contact/source constraints, actual route construction, source membership,
energy domination, contraction or Proposition9.9 cover are claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompatibleRouteLinearSpace

noncomputable section

variable {E S H R G : Type*} (d : ℕ)
  (h : H → E) (r : R → E) (g : G → E) (route : R → H ⊕ G)
  (bottom top : S → Fin 2 → E) (kind : S → AtomKind) (omega : S → Velocity d)

private def pairRead (slots : S → Fin 2 → E) (s : S) :
    (E → Velocity d) →ₗ[ℝ] (Velocity d × Velocity d) :=
  (LinearMap.proj (slots s 0)).prod (LinearMap.proj (slots s 1))

private def branchMap (atomKind : AtomKind) (normal : Velocity d) :
    (Velocity d × Velocity d) →ₗ[ℝ] (Velocity d × Velocity d) :=
  match atomKind with
  | .C => HardSphere.collisionLinearMap normal
  | .O => LinearMap.id

private def routeResidual : (E → Velocity d) →ₗ[ℝ] (R → Velocity d) :=
  LinearMap.pi (fun i => (LinearMap.proj (r i) : (E → Velocity d) →ₗ[ℝ] Velocity d) -
    LinearMap.proj (Sum.elim h g (route i)))

private def selectedResidual :
    (E → Velocity d) →ₗ[ℝ] (S → Velocity d × Velocity d) :=
  LinearMap.pi (fun s => pairRead d top s -
    (branchMap d (kind s) (omega s)).comp (pairRead d bottom s))

/-- The actual selected C/O equations and route readbacks as a genuine
linear subspace of edge assignments. All fixed coordinates stay variable. -/
def compatibleSpace : Submodule ℝ (E → Velocity d) :=
  LinearMap.ker (routeResidual d h r g route) ⊓
    LinearMap.ker (selectedResidual d bottom top kind omega)

private theorem mem_space_pair_iff (x : E → Velocity d) :
    x ∈ compatibleSpace d h r g route bottom top kind omega ↔
      (∀ i : R, x (r i) = x (Sum.elim h g (route i))) ∧
      ∀ s : S, (x (top s 0), x (top s 1)) =
        branchMap d (kind s) (omega s) (x (bottom s 0), x (bottom s 1)) := by
  change (routeResidual d h r g route x = 0 ∧
    selectedResidual d bottom top kind omega x = 0) ↔ _
  constructor
  · rintro ⟨routed, selected⟩
    constructor
    · intro i
      have atIndex := congrFun routed i
      change x (r i) - x (Sum.elim h g (route i)) = 0 at atIndex
      exact sub_eq_zero.mp atIndex
    · intro s
      have atIndex := congrFun selected s
      change (x (top s 0), x (top s 1)) -
        branchMap d (kind s) (omega s) (x (bottom s 0), x (bottom s 1)) = 0 at atIndex
      exact sub_eq_zero.mp atIndex
  · rintro ⟨routed, selected⟩
    constructor
    · funext i
      exact sub_eq_zero.mpr (routed i)
    · funext s
      exact sub_eq_zero.mpr (selected s)

/-- Membership is exactly the displayed fixed-normal C collision pair,
the two selected O copies, and literal routed coordinate equality. -/
theorem mem_compatibleSpace_iff (x : E → Velocity d) :
    x ∈ compatibleSpace d h r g route bottom top kind omega ↔
      (∀ i : R, x (r i) = Sum.elim (fun j => x (h j)) (fun j => x (g j)) (route i)) ∧
      (∀ s : S, kind s = .C →
        x (top s 0) = HardSphere.postVelocity (x (bottom s 0)) (x (bottom s 1)) (omega s) ∧
        x (top s 1) = HardSphere.postPartnerVelocity
          (x (bottom s 0)) (x (bottom s 1)) (omega s)) ∧
      (∀ s : S, kind s = .O →
        x (top s 0) = x (bottom s 0) ∧ x (top s 1) = x (bottom s 1)) := by
  rw [mem_space_pair_iff]
  have routed (i : R) : x (Sum.elim h g (route i)) =
      Sum.elim (fun j => x (h j)) (fun j => x (g j)) (route i) := by
    cases route i <;> rfl
  constructor
  · rintro ⟨readback, selected⟩
    refine ⟨fun i => (readback i).trans (routed i), ?_, ?_⟩
    · intro s isC
      have pair := selected s
      simp only [branchMap, isC, HardSphere.collisionLinearMap_apply,
        HardSphere.collisionMap, Prod.mk.injEq] at pair
      exact pair
    · intro s isO
      have pair := selected s
      simp only [branchMap, isO, LinearMap.id_apply, Prod.mk.injEq] at pair
      exact pair
  · rintro ⟨readback, collision, copies⟩
    refine ⟨fun i => (readback i).trans (routed i).symm, ?_⟩
    intro s
    cases atomKind : kind s with
    | C =>
        simpa only [branchMap, atomKind, HardSphere.collisionLinearMap_apply,
          HardSphere.collisionMap, Prod.mk.injEq] using collision s atomKind
    | O =>
        simpa only [branchMap, atomKind, LinearMap.id_apply, Prod.mk.injEq]
          using copies s atomKind

/-- A finite literal edge carrier makes the compatible space finite
dimensional, without any injectivity or solvability hypothesis. -/
theorem finiteDimensional_compatibleSpace [Fintype E] :
    FiniteDimensional ℝ (compatibleSpace d h r g route bottom top kind omega) := by
  infer_instance

/-- Canonical linear extraction of any named family from the compatible
space. In particular the SAME construction reads F, H, R and tagged G. -/
def coordinateRead {I : Type*} (name : I → E) :
    compatibleSpace d h r g route bottom top kind omega →ₗ[ℝ] (I → Velocity d) :=
  (LinearMap.pi (fun i => (LinearMap.proj (name i) : (E → Velocity d) →ₗ[ℝ] Velocity d))).comp
    (compatibleSpace d h r g route bottom top kind omega).subtype

/-- Exact coordinate readback, with no extension or chosen representative. -/
theorem coordinateRead_apply {I : Type*} (name : I → E)
    (x : compatibleSpace d h r g route bottom top kind omega) (i : I) :
    coordinateRead d h r g route bottom top kind omega name x i = x.val (name i) := rfl

end

end Boltzmann.Molecule.CompatibleRouteLinearSpace
