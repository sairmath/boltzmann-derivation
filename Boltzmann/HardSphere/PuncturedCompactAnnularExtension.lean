module

public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Compact tests on the punctured paired space have genuine annular extensions


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed page82,
the equator integration between (9.44) and (9.45). This supplies the actual
compact-test extension needed to identify locally finite incidence measures
on nonzero velocities. The open-subspace test is extended by zero, not by
an assumed ambient representative. Compactness derives a positive excluded
velocity radius. No measure identity, regularity, or integrability premise
is introduced, and no arbitrary measurable test identity is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PuncturedCompactAnnularExtension

open Set
open scoped CompactlySupported NNReal

noncomputable section

/-- Every actual compact continuous nonnegative test on the punctured paired
space has a continuous compact real zero extension vanishing on a genuine
positive velocity ball. Its values on the open subspace are unchanged. -/
theorem exists_real_compact_annular_extension {d : ℕ}
    (f : C_c({p : CollisionNormal d × Velocity d | p.2 ≠ 0}, ℝ≥0)) :
    ∃ (G : CollisionNormal d × Velocity d → ℝ) (a : ℝ),
      Continuous G ∧ HasCompactSupport G ∧ 0 < a ∧
      (∀ p : {p : CollisionNormal d × Velocity d | p.2 ≠ 0},
        G p = (f p : ℝ)) ∧
      (∀ (n : CollisionNormal d) (z : Velocity d), ‖z‖ < a → G (n, z) = 0) := by
  classical
  let X := CollisionNormal d × Velocity d
  let U : Set X := {p | p.2 ≠ 0}
  have openU : IsOpen U := isClosed_singleton.isOpen_compl.preimage continuous_snd
  let fR : U → ℝ := fun p => (f p : ℝ)
  have continuousFR : Continuous fR := by
    exact NNReal.continuous_coe.comp f.continuous
  have compactFR : HasCompactSupport fR :=
    f.hasCompactSupport.comp_left (g := fun r : ℝ≥0 => (r : ℝ)) rfl
  let G : X → ℝ := Subtype.val.extend fR 0
  have continuousG : Continuous G :=
    HasCompactSupport.continuous_extend_zero openU continuousFR compactFR
  have compactG : HasCompactSupport G := compactFR.extend_zero continuous_subtype_val
  have supportU : tsupport G ⊆ U :=
    (compactFR.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  let K : Set (Velocity d) := Prod.snd '' tsupport G
  have compactK : IsCompact K := compactG.image continuous_snd
  have zeroOutside : (0 : Velocity d) ∉ K := by
    rintro ⟨p, hp, hz⟩
    exact supportU hp hz
  obtain ⟨a, ha, ballOutside⟩ :=
    Metric.isOpen_iff.mp compactK.isClosed.isOpen_compl 0 zeroOutside
  refine ⟨G, a, continuousG, compactG, ha, ?_, ?_⟩
  · intro p
    exact Subtype.val_injective.extend_apply fR 0 p
  · intro n z hz
    apply image_eq_zero_of_notMem_tsupport
    intro member
    have outside : z ∉ K := ballOutside (by
      simpa only [Metric.mem_ball, dist_zero_right] using hz)
    exact outside ⟨(n, z), member, rfl⟩

end

end Boltzmann.HardSphere.PuncturedCompactAnnularExtension
