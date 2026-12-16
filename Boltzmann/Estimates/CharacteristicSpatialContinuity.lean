module

public import Boltzmann.Kinetic.MildSolution
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Joint time-position continuity from characteristic continuity

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7
and 188--189, especially the actual characteristic geometry of (A.6).
This module proves only a topology implication for one specified density
and one fixed velocity, not a solution or representative construction.

In characteristic coordinates F(t,y)=q(t,y+t*v,v). The supplied spatial
Lipschitz constant is unchanged by translation. Mathlib's genuine
uniform-Lipschitz/continuous-section product theorem, proved by a triangle
estimate, gives joint continuity of F on the closed time-position domain.
The continuous inverse shear (t,x) -> (t,x-t*v) restores physical position.

The same q is retained. There is no velocity continuity, measurability,
pointwise finiteness, equation, or desired joint continuity premise.
Both endpoints, T=0, L=0 and arbitrary dimension are allowed. A sign
premise on T is unnecessary: a negative T gives the empty domain. No claim
is made outside the closed interval or about derivatives or ordinary norms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Set
open scoped NNReal ENNReal Topology

noncomputable section

/-- At a fixed velocity, actual characteristic-time continuity and a
uniform spatial Lipschitz bound imply joint physical time-position
continuity on the entire closed interval. -/
theorem continuousOn_time_position_of_characteristic_of_uniform_spatial_lipschitz
    {d : ℕ} (q : TimeDependentDensity d) (v : Velocity d)
    {T : ℝ} {L : ℝ≥0}
    (hchar : ∀ x : Position d,
      ContinuousOn (fun t : ℝ => (q t (freeTransport t (x, v))).toReal) (Icc 0 T))
    (hspatial : ∀ t ∈ Icc 0 T,
      LipschitzWith L (fun x : Position d => (q t (x, v)).toReal)) :
    ContinuousOn (fun p : ℝ × Position d => (q p.1 (p.2, v)).toReal)
      ((Icc 0 T) ×ˢ (univ : Set (Position d))) := by
  let F : ℝ × Position d → ℝ := fun p =>
    (q p.1 (freeTransport p.1 (p.2, v))).toReal
  have hF : ContinuousOn F ((Icc 0 T) ×ˢ (univ : Set (Position d))) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' F L
    · intro t ht
      apply lipschitzOnWith_univ.mpr
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [F, freeTransport, dist_add_right] using
        (hspatial t ht).dist_le_mul (x + t • v) (y + t • v)
    · intro x _hx
      exact hchar x
  let shear : ℝ × Position d → ℝ × Position d := fun p => (p.1, p.2 - p.1 • v)
  have hshear : Continuous shear := by
    dsimp only [shear]
    fun_prop
  have hmaps : MapsTo shear ((Icc 0 T) ×ˢ (univ : Set (Position d)))
      ((Icc 0 T) ×ˢ (univ : Set (Position d))) := by
    intro p hp
    exact ⟨hp.1, mem_univ _⟩
  apply (hF.comp hshear.continuousOn hmaps).congr
  intro p _hp
  simp only [Function.comp_apply, F, shear, freeTransport, sub_add_cancel]

end

end Boltzmann.Kinetic
