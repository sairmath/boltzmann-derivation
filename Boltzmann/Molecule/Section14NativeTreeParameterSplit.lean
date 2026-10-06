module

public import Boltzmann.Molecule.Section14OriginalTreeParameterSplit
public import Boltzmann.Molecule.Definition73AtomLinearization
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proposition 14.4: actual native scheduled parameters in root/child coordinates

The existing atom split is composed with the actual original schedule.
The resulting chart acts on the literal finite parameter family used by
the original surface integral, with exact inverse readers and native law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory
open scoped ENNReal
noncomputable section

variable (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (schedule : M.data.incidence.Definition73AtomLinearization) (d : ℕ)

local notation "First" => {atom : M.data.incidence.Atom // atom ∈ M.section14OriginalChildDescendants root presentation 0}
local notation "Second" => {atom : M.data.incidence.Atom // atom ∈ M.section14OriginalChildDescendants root presentation 1}
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "mu" => Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- Exact measurable root/children chart for the finite original native
surface parameters in their actual original schedule. -/
def section14NativeTreeParameterSplit :
    (Fin M.data.incidence.atomCount → Parameters) ≃ᵐ Parameters × ((First → Parameters) × (Second → Parameters)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : M.data.incidence.Atom => Parameters) schedule.atomAt).trans
    (M.section14OriginalTreeParameterSplit root allDescendants rhoZero presentation d)

/-- The chart reads the actual original schedule positions of the root
and every original atom in each actual descendant branch. -/
theorem section14NativeTreeParameterSplit_readers
    (values : Fin M.data.incidence.atomCount → Parameters) :
    M.section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d values =
      (values (schedule.indexOf root), (fun atom : First => values (schedule.indexOf atom.val),
        fun atom : Second => values (schedule.indexOf atom.val))) := by
  have reader (atom : M.data.incidence.Atom) :
      MeasurableEquiv.piCongrLeft (fun _ : M.data.incidence.Atom => Parameters) schedule.atomAt values atom =
        values (schedule.indexOf atom) := by
    simpa only [schedule.atomAt_indexOf] using
      MeasurableEquiv.piCongrLeft_apply_apply schedule.atomAt (β := fun _ : M.data.incidence.Atom => Parameters) values (schedule.indexOf atom)
  change M.section14OriginalTreeParameterSplit root allDescendants rhoZero presentation d
    (MeasurableEquiv.piCongrLeft (fun _ : M.data.incidence.Atom => Parameters) schedule.atomAt values) = _
  rw [M.section14OriginalTreeParameterSplit_readers]
  exact Prod.ext (reader root) (Prod.ext (funext (fun atom => reader atom.val)) (funext (fun atom => reader atom.val)))

/-- The inverse chart puts every root and branch parameter back at the
same original schedule position, with no supplied parameter alignment. -/
theorem section14NativeTreeParameterSplit_inverse_readers
    (point : Parameters × ((First → Parameters) × (Second → Parameters))) :
    let values := (M.section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d).symm point
    (values (schedule.indexOf root), (fun atom : First => values (schedule.indexOf atom.val),
      fun atom : Second => values (schedule.indexOf atom.val))) = point := by
  have readers := M.section14NativeTreeParameterSplit_readers root allDescendants rhoZero presentation schedule d
    ((M.section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d).symm point)
  rw [MeasurableEquiv.apply_symm_apply] at readers
  exact readers.symm

/-- The actual scheduled angular law has exactly the root/children product
measure, including the native unit-mass empty family for a missing child. -/
theorem measurePreserving_section14NativeTreeParameterSplit :
    MeasurePreserving (M.section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d)
      (Measure.pi (fun _ : Fin M.data.incidence.atomCount => mu))
      ((mu).prod ((Measure.pi (fun _ : First => mu)).prod (Measure.pi (fun _ : Second => mu)))) := by
  letI : SigmaFinite (mu) := inferInstance
  exact (M.measurePreserving_section14OriginalTreeParameterSplit root allDescendants rhoZero presentation d).comp
    (measurePreserving_piCongrLeft (fun _ : M.data.incidence.Atom => mu) schedule.atomAt)

/-- Exact Tonelli identity for a measurable whole test of the actual
scheduled original surface parameters. -/
theorem section14_lintegral_native_tree_parameter_fubini
    {Q : (Fin M.data.incidence.atomCount → Parameters) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ values, Q values ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => mu)) =
      ∫⁻ rootParameters, ∫⁻ firstParameters, ∫⁻ secondParameters,
        Q ((M.section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d).symm
          (rootParameters, (firstParameters, secondParameters)))
        ∂Measure.pi (fun _ : Second => mu)
        ∂Measure.pi (fun _ : First => mu) ∂mu := by
  letI : SigmaFinite (mu) := inferInstance
  let chart := M.section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d
  have htest := hQ.comp chart.symm.measurable
  calc
    _ = ∫⁻ point, Q (chart.symm point)
        ∂(mu).prod ((Measure.pi (fun _ : First => mu)).prod (Measure.pi (fun _ : Second => mu))) :=
      ((M.measurePreserving_section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d).symm.lintegral_comp hQ).symm
    _ = _ := by
      change (∫⁻ point, (Q ∘ chart.symm) point ∂(mu).prod
        ((Measure.pi (fun _ : First => mu)).prod (Measure.pi (fun _ : Second => mu)))) = _
      rw [lintegral_prod _ htest.aemeasurable]
      apply lintegral_congr
      intro rootParameters
      exact lintegral_prod _ ((htest.comp (measurable_const.prodMk measurable_id)).aemeasurable)

/-- Signed Fubini for the actual scheduled original test. Integrability is
required on that original test; no source-factorization premise is used. -/
theorem section14_integral_native_tree_parameter_fubini
    {Q : (Fin M.data.incidence.atomCount → Parameters) → ℝ}
    (hQ : Integrable Q (Measure.pi (fun _ : Fin M.data.incidence.atomCount => mu))) :
    (∫ values, Q values ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => mu)) =
      ∫ rootParameters, ∫ firstParameters, ∫ secondParameters,
        Q ((M.section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d).symm
          (rootParameters, (firstParameters, secondParameters)))
        ∂Measure.pi (fun _ : Second => mu)
        ∂Measure.pi (fun _ : First => mu) ∂mu := by
  letI : SigmaFinite (mu) := inferInstance
  let chart := M.section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d
  have law := M.measurePreserving_section14NativeTreeParameterSplit root allDescendants rhoZero presentation schedule d
  have htest := law.symm.integrable_comp_of_integrable hQ
  calc
    _ = ∫ point, Q (chart.symm point)
        ∂(mu).prod ((Measure.pi (fun _ : First => mu)).prod (Measure.pi (fun _ : Second => mu))) :=
      (law.symm.integral_comp' Q).symm
    _ = ∫ rootParameters, ∫ pair,
        Q (chart.symm (rootParameters, pair))
        ∂(Measure.pi (fun _ : First => mu)).prod (Measure.pi (fun _ : Second => mu)) ∂mu :=
      integral_prod _ htest
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [htest.prod_right_ae] with rootParameters hroot
      exact integral_prod _ hroot

end
end Boltzmann.Molecule.LabeledMolecule
