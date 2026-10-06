module

public import Boltzmann.HardSphere.Section5CanonicalProductCoordinates
public import Boltzmann.HardSphere.AlexanderModifiedNullImages

/-!
# Integrating the complete canonical geometric fiber over its complement

The exact product chart identifies every raw fiber, including exceptional
fallbacks. Original joint L1 and the actual native forward-null-image law
exclude all bad input sections on one output conull set. The remaining
fiber is genuinely finite, so ordinary integration commutes with its sum.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance marginalComplementLabelFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) (query : ℝ≥0)

/-- Literal full fibers at a frozen complement are precisely the native
geometric fibers, with the original coupled density. -/
theorem canonicalOperator_fixedComplement
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Configuration d (M.molecule.data.incidence.lineCount))
    (frozen : Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
    phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau query) density
      ((canonicalProductCoordinates M bounds d).symm (output, frozen)) =
    phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial query)
      (fun initial => density ((canonicalProductCoordinates M bounds d).symm (initial, frozen))) output := by
  let chart := canonicalProductCoordinates M bounds d
  let flow := canonicalGeometricUpdate M deleted bounds hd positive tau query
  let native := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial query
  have fiberRead (initial : Definition51FullConfiguration d N) :
      flow initial = chart.symm (output, frozen) ↔
        native (chart initial).1 = output ∧ (chart initial).2 = frozen := by
    constructor
    · intro equal
      have chartEqual := congrArg chart equal
      rw [canonicalProductCoordinates_flow M bounds deleted hd positive tau query,
        chart.apply_symm_apply] at chartEqual
      exact Prod.mk.inj chartEqual
    · intro equal
      apply chart.injective
      rw [canonicalProductCoordinates_flow M bounds deleted hd positive tau query, chart.apply_symm_apply]
      exact Prod.ext equal.1 equal.2
  let fibers : {initial // flow initial = chart.symm (output, frozen)} ≃
      {initial // native initial = output} := {
    toFun := fun initial => ⟨(chart initial.1).1, ((fiberRead initial.1).mp initial.2).1⟩
    invFun := fun initial => ⟨chart.symm (initial.1, frozen), (fiberRead _).mpr (by
      rw [chart.apply_symm_apply]
      exact ⟨initial.2, rfl⟩)⟩
    left_inv := fun initial => by
      apply Subtype.ext
      apply chart.injective
      rw [chart.apply_symm_apply]
      exact Prod.ext rfl ((fiberRead initial.1).mp initial.2).2.symm
    right_inv := fun initial => by
      apply Subtype.ext
      exact congrArg Prod.fst (chart.apply_symm_apply (initial.1, frozen)) }
  have reindex := fibers.tsum_eq (fun initial => density (chart.symm (initial.1, frozen)))
  change (∑' initial : {initial // flow initial = chart.symm (output, frozen)}, density initial.1) =
    ∑' initial : {initial // native initial = output}, density (chart.symm (initial.1, frozen))
  rw [← reindex]
  apply tsum_congr
  intro initial
  apply congrArg density
  apply chart.injective
  rw [chart.apply_symm_apply]
  exact Prod.ext rfl ((fiberRead initial.1).mp initial.2).2

/-- Original joint L1 justifies integrating the actual canonical raw
operator over the literal complementary coordinates. -/
theorem ae_canonicalOperator_complementIntegral
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    ∀ᵐ output : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      (∫ frozen : Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule),
        phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau query) density
          ((canonicalProductCoordinates M bounds d).symm (output, frozen))) =
        phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial query)
          (fun initial => ∫ frozen : Definition51ComplementConfiguration d
            (definition510Equation517LabeledMoleculeParticleSubset N M.molecule),
            density ((canonicalProductCoordinates M bounds d).symm (initial, frozen))) output := by
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  let chart := canonicalProductCoordinates M bounds d
  let native := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial query
  let kernel := fun initial frozen => density (chart.symm (initial, frozen))
  have joint := ((canonicalProductCoordinates_measurePreserving M bounds d).symm chart).integrable_comp_of_integrable inputL1
  have sections : ∀ᵐ initial ∂volume, Integrable (kernel initial) volume := joint.prod_right_ae
  have badNull : volume {initial | ¬ Integrable (kernel initial) volume} = 0 := ae_iff.mp sections
  have imageNull : volume (native '' {initial | ¬ Integrable (kernel initial) volume}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) query badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  have finite : {initial | native initial = output}.Finite :=
    finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) query output
  letI : Fintype {initial // native initial = output} := finite.fintype
  have each (initial : {initial // native initial = output}) : Integrable (kernel initial.1) volume := by
    by_contra bad
    exact outside ⟨initial.1, bad, initial.2⟩
  simp_rw [canonicalOperator_fixedComplement M deleted bounds hd positive tau query density]
  change (∫ frozen : Complement, ∑' initial : {initial // native initial = output}, kernel initial.1 frozen) =
    ∑' initial : {initial // native initial = output}, ∫ frozen : Complement, kernel initial.1 frozen
  simp only [tsum_fintype]
  exact integral_finsetSum Finset.univ (fun initial _ => each initial)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
