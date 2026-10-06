module

public import Boltzmann.Molecule.Definition73FixedBottomPrintedCoordinates
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Exact finite Dirac targets for the printed residual coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
printed page 64, and the coordinate integrations of Proposition 7.5,
printed pages 66--67. The actual printed phase/radius coordinates have
target `(0, epsilon)`: the zero is the original ordered pair of vector
phase residuals, while the last real coordinate is the radius itself.

This module identifies the finite product of those local Dirac targets
with the Dirac measure at the constant target on the actual atom carrier.
Each local target splits into vector-zero and prescribed-radius factors.
An explicit measurable equivalence subtracts epsilon from the last real
coordinate only; it sends these local and finite-history targets to zero.
Its formula on the actual printed local coordinate map is proved literally.

The products are explicit `Measure.pi` and `Measure.prod`, not an inferred
ambient volume. Empty atom carriers, every real epsilon and every natural
dimension are included. These are finite target-measure representation
bridges only: no inverse pullback measure, Jacobian, volume substitution,
contact-state existence, distribution product or global Delta identity is
defined or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- Preserve the ordered vector residual and translate only the actual
radius to radius-minus-epsilon; the inverse adds epsilon back. -/
def definition73PrintedRadiusResidualMeasurableEquiv {d : ℕ} (epsilon : ℝ) :
    Definition73LocalPhaseTimeOutput d ≃ᵐ Definition73LocalPhaseTimeOutput d where
  toEquiv :=
    { toFun := fun output ↦ (output.1, output.2 - epsilon)
      invFun := fun output ↦ (output.1, output.2 + epsilon)
      left_inv := by
        intro output
        exact Prod.ext rfl (sub_add_cancel output.2 epsilon)
      right_inv := by
        intro output
        exact Prod.ext rfl (add_sub_cancel_right output.2 epsilon) }
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_const)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_const)

/-- The translation of the original printed map has exactly the four
printed vector residuals and the literal scalar contact residual. -/
theorem definition73PrintedRadiusResidualMeasurableEquiv_phaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (output : Definition73LocalPhaseTimeOutput d) :
    definition73PrintedRadiusResidualMeasurableEquiv epsilon
        (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming output) =
      (definition73PrintedVectorResidual kind epsilon (output.2, incoming) output.1,
        ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖ - epsilon) :=
  rfl

/-- The prescribed local phase/radius target splits with the original
ordered vector block first and the real radial coordinate last. -/
theorem definition73PrintedResidualDirac_eq_vector_prod_radius {d : ℕ} (epsilon : ℝ) :
    (Measure.dirac ((0 : PhasePoint d × PhasePoint d), epsilon) :
        Measure (Definition73LocalPhaseTimeOutput d)) =
      (Measure.dirac (0 : PhasePoint d × PhasePoint d)).prod (Measure.dirac epsilon) :=
  Measure.dirac_prod_dirac.symm

/-- The same target consists of four individual vector Diracs and the
radius Dirac, in the existing ordered position-before-velocity grouping. -/
theorem definition73PrintedResidualDirac_eq_four_vector_prod_radius {d : ℕ}
    (epsilon : ℝ) :
    (Measure.dirac ((0 : PhasePoint d × PhasePoint d), epsilon) :
        Measure (Definition73LocalPhaseTimeOutput d)) =
      (((Measure.dirac (0 : Position d)).prod (Measure.dirac (0 : Velocity d))).prod
        ((Measure.dirac (0 : Position d)).prod (Measure.dirac (0 : Velocity d)))).prod
          (Measure.dirac epsilon) := by
  simp only [Measure.dirac_prod_dirac]
  rfl

/-- On the complete actual finite atom carrier, the product of local
Dirac targets is exactly the Dirac measure at the constant target. -/
theorem definition73PrintedResidualDirac_pi {M : RawIncidence} {d : ℕ} (epsilon : ℝ) :
    Measure.pi (fun _ : M.Atom ↦
      (Measure.dirac ((0 : PhasePoint d × PhasePoint d), epsilon) :
        Measure (Definition73LocalPhaseTimeOutput d))) =
      Measure.dirac (fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon)) := by
  classical
  letI : MeasurableSingletonClass (PhasePoint d) := by infer_instance
  letI : MeasurableSingletonClass (Definition73LocalPhaseTimeOutput d) := by infer_instance
  letI : MeasurableSingletonClass (M.Atom → Definition73LocalPhaseTimeOutput d) := by
    infer_instance
  apply Measure.pi_eq
  intro sets _
  by_cases hall : ∀ atom : M.Atom, ((0 : PhasePoint d × PhasePoint d), epsilon) ∈ sets atom
  · have hmem : (fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon)) ∈
        Set.pi Set.univ sets := fun atom _ ↦ hall atom
    rw [Measure.dirac_apply_of_mem hmem]
    symm
    apply Finset.prod_eq_one
    intro atom _
    exact Measure.dirac_apply_of_mem (hall atom)
  · have hnotmem : (fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon)) ∉
        Set.pi Set.univ sets := by
      intro hmem
      exact hall (fun atom ↦ hmem atom (Set.mem_univ atom))
    obtain ⟨atom, hatom⟩ := not_forall.mp hall
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnotmem]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ atom)
    rw [Measure.dirac_apply, Set.indicator_of_notMem hatom]

/-- Translating the true local target produces the all-zero vector and
scalar residual target, without an additional factor. -/
theorem map_definition73PrintedRadiusResidualMeasurableEquiv_dirac {d : ℕ}
    (epsilon : ℝ) :
    Measure.map (definition73PrintedRadiusResidualMeasurableEquiv (d := d) epsilon)
      (Measure.dirac ((0 : PhasePoint d × PhasePoint d), epsilon)) =
      Measure.dirac (0 : Definition73LocalPhaseTimeOutput d) := by
  rw [Measure.map_dirac'
    (definition73PrintedRadiusResidualMeasurableEquiv epsilon).measurable]
  congr 1
  change ((0 : PhasePoint d × PhasePoint d), epsilon - epsilon) =
    (0 : Definition73LocalPhaseTimeOutput d)
  exact Prod.ext rfl (sub_self epsilon)

/-- Applying the same literal translation at every actual atom sends the
finite product target to the Dirac measure at the constant zero history. -/
theorem map_definition73PrintedRadiusResidualMeasurableEquiv_pi_dirac
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ) :
    Measure.map (fun residuals : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        fun atom ↦ definition73PrintedRadiusResidualMeasurableEquiv epsilon (residuals atom))
      (Measure.pi (fun _ : M.Atom ↦
        (Measure.dirac ((0 : PhasePoint d × PhasePoint d), epsilon) :
          Measure (Definition73LocalPhaseTimeOutput d)))) =
      Measure.dirac (fun _ : M.Atom ↦ (0 : Definition73LocalPhaseTimeOutput d)) := by
  have htranslation : Measurable
      (fun residuals : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        fun atom ↦ definition73PrintedRadiusResidualMeasurableEquiv epsilon (residuals atom)) :=
    measurable_pi_lambda _ fun atom ↦
      (definition73PrintedRadiusResidualMeasurableEquiv epsilon).measurable.comp
        (measurable_pi_apply atom)
  rw [definition73PrintedResidualDirac_pi epsilon, Measure.map_dirac' htranslation]
  congr 1
  funext atom
  change ((0 : PhasePoint d × PhasePoint d), epsilon - epsilon) =
    (0 : Definition73LocalPhaseTimeOutput d)
  exact Prod.ext rfl (sub_self epsilon)

end

end Boltzmann.Molecule
