module

public import Boltzmann.Molecule.AssociatedIntegral
public import Boltzmann.Kinetic.Mass

/-!
# The literal final shear in equation (5.93)

The duration is the printed REAL positive part `(ellHi - ell2[p])_+ * tau`.
In particular the root sentinel `ellHi + 1` has duration zero, as required
by footnote 9. The final shear therefore acts on the actual nonroot product
Lebesgue variables with the root configuration fixed. Its measurable
equivalence preserves that measure, real integrability and the real integral.

These statements prove only this change of variables. They do not assert the
supported-flow composition (5.92)--(5.94), any convergence hypothesis, or the
weighted estimate (5.88). No initial/terminal configuration is reselected.
-/

@[expose] public section

namespace Boltzmann.Molecule

open MeasureTheory Boltzmann.Kinetic

noncomputable section

/-- The exact positive-part duration of the final shear in (5.93). The
subtraction takes place in the reals, including the root sentinel endpoint. -/
def equation593FinalShearDuration (data : MoleculeData) (tau : ℝ)
    (line : data.incidence.Line) : ℝ :=
  max ((data.layers.bounds.ellHi : ℝ) -
    ((data.layers.finishLayer line).endpointIndex : ℝ)) 0 * tau

/-- The actual root lifespan makes the final displacement zero; no root
coordinate is integrated out or moved by the final shear. -/
theorem equation593FinalShearDuration_root (data : MoleculeData) (tau : ℝ)
    (root : RootLine data.layers) :
    equation593FinalShearDuration data tau root.1 = 0 := by
  have hroot := (data.layers.isRootLine_iff_endpointIndex root.1).mp root.2
  unfold equation593FinalShearDuration
  rw [hroot]
  have hle : (data.layers.bounds.ellHi : ℝ) -
      ((data.layers.bounds.ellHi + 1 : ℕ) : ℝ) ≤ 0 := by
    simp
  rw [max_eq_right hle, zero_mul]

/-- The full normalized-configuration map `T₂` printed in (5.93). Each
particle keeps its velocity and moves along it for its own literal duration. -/
def equation593FinalShear {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence) (tau : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    Boltzmann.Configuration d data.incidence.lineCount :=
  fun label ↦ freeTransport
    (equation593FinalShearDuration data tau (labels.symm label)) (z label)

/-- The same final shear on precisely the nonroot integration variables,
as an actual measurable equivalence with coordinatewise inverse transport. -/
def equation593NonrootShearMeasurableEquiv (d : ℕ) (data : MoleculeData)
    (tau : ℝ) : MoleculeNonrootConfiguration d data ≃ᵐ
      MoleculeNonrootConfiguration d data :=
  MeasurableEquiv.piCongrRight fun line : NonrootLine data.layers ↦
    freeTransportMeasurableEquiv
      (equation593FinalShearDuration data tau line.1)

/-- Literal chart assembly identifies the full final shear with the nonroot
shear at the SAME fixed root configuration. -/
theorem equation593FinalShear_assemble {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence) (tau : ℝ)
    (root : MoleculeRootConfiguration d data)
    (nonroot : MoleculeNonrootConfiguration d data) :
    equation593FinalShear labels tau
        (assembleMoleculeConfiguration labels (root, nonroot)) =
      assembleMoleculeConfiguration labels
        (root, equation593NonrootShearMeasurableEquiv d data tau nonroot) := by
  classical
  funext label
  obtain ⟨line, rfl⟩ := labels.surjective label
  by_cases hroot : data.layers.IsRootLine line
  · let r : RootLine data.layers := ⟨line, hroot⟩
    have hzero := equation593FinalShearDuration_root data tau r
    change freeTransport (equation593FinalShearDuration data tau
        (labels.symm (labels r.1)))
        (assembleMoleculeConfiguration labels (root, nonroot) (labels r.1)) =
      assembleMoleculeConfiguration labels
        (root, equation593NonrootShearMeasurableEquiv d data tau nonroot)
        (labels r.1)
    rw [Equiv.symm_apply_apply, assembleMoleculeConfiguration_root_apply,
      assembleMoleculeConfiguration_root_apply, hzero, freeTransport_zero]
  · let p : NonrootLine data.layers := ⟨line, hroot⟩
    change freeTransport (equation593FinalShearDuration data tau
        (labels.symm (labels p.1)))
        (assembleMoleculeConfiguration labels (root, nonroot) (labels p.1)) =
      assembleMoleculeConfiguration labels
        (root, equation593NonrootShearMeasurableEquiv d data tau nonroot)
        (labels p.1)
    rw [Equiv.symm_apply_apply, assembleMoleculeConfiguration_nonroot_apply,
      assembleMoleculeConfiguration_nonroot_apply]
    rfl

/-- Product Lebesgue preservation on the actual finite nonroot carrier.
There is no cardinality replacement, determinant assumption or epsilon change. -/
theorem measurePreserving_equation593NonrootShear (d : ℕ)
    (data : MoleculeData) (tau : ℝ) :
    MeasurePreserving (equation593NonrootShearMeasurableEquiv d data tau)
      volume volume := by
  change MeasurePreserving
    (fun (z : MoleculeNonrootConfiguration d data) (line : NonrootLine data.layers) ↦
      freeTransport (equation593FinalShearDuration data tau line.1) (z line))
      volume volume
  exact volume_preserving_pi fun line : NonrootLine data.layers ↦
    measurePreserving_freeTransport
      (equation593FinalShearDuration data tau line.1)

/-- The actual real fixed-root integrand is integrable before the final shear
if and only if it is integrable after it. No integrability is inferred from a
totalized integral identity. -/
theorem integrable_equation593FinalShear_fixedRoot_iff {d : ℕ}
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    (tau : ℝ) (root : MoleculeRootConfiguration d data)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ) :
    Integrable (fun nonroot : MoleculeNonrootConfiguration d data ↦
      f (equation593FinalShear labels tau
        (assembleMoleculeConfiguration labels (root, nonroot)))) ↔
    Integrable (fun nonroot : MoleculeNonrootConfiguration d data ↦
      f (assembleMoleculeConfiguration labels (root, nonroot))) := by
  simp_rw [equation593FinalShear_assemble]
  exact (measurePreserving_equation593NonrootShear d data tau).integrable_comp_emb
    (g := fun nonroot : MoleculeNonrootConfiguration d data ↦
      f (assembleMoleculeConfiguration labels (root, nonroot)))
    (equation593NonrootShearMeasurableEquiv d data tau).measurableEmbedding

/-- Equation (5.93)'s final shear leaves the literal fixed-root nonroot real
integral unchanged. The separate integrability iff supplies its genuine L1
domain whenever needed; this change-of-variables identity is unconditional. -/
theorem integral_equation593FinalShear_fixedRoot {d : ℕ}
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    (tau : ℝ) (root : MoleculeRootConfiguration d data)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ) :
    (∫ nonroot : MoleculeNonrootConfiguration d data,
      f (equation593FinalShear labels tau
        (assembleMoleculeConfiguration labels (root, nonroot)))) =
    ∫ nonroot : MoleculeNonrootConfiguration d data,
      f (assembleMoleculeConfiguration labels (root, nonroot)) := by
  simp_rw [equation593FinalShear_assemble]
  exact (measurePreserving_equation593NonrootShear d data tau).integral_comp
    (equation593NonrootShearMeasurableEquiv d data tau).measurableEmbedding
    (fun nonroot ↦ f (assembleMoleculeConfiguration labels (root, nonroot)))

end

end Boltzmann.Molecule
