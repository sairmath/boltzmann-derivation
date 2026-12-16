module

public import Boltzmann.Molecule.NativeTerminalPositionMap
public import Boltzmann.HardSphere.NativePositionResidualJacobian
public import Boltzmann.HardSphere.NativePositionResidualInjectivity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A jointly measurable inverse of the actual terminal-position family


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the substitution following (9.45). The original anchor,
both signed clocks, terminal velocity and both native reference-sphere
vectors are passive coordinates of one fiber-preserving Borel map.
Its restriction to the actual separated two-hemisphere domain is a
measurable embedding by genuine parameterwise injectivity and the
standard-Borel embedding theorem. Thus its inverse is jointly measurable,
not a collection of independently chosen measurable fiber inverses.

The threshold is fixed by dimension before all geometric parameters.
The nonzero clock and scalar smallness restrictions are part of the
displayed measurable domain. The original closed speed/hemisphere branch
is unchanged. A disjoint raw-state indicator, when used subsequently,
must still retain its strict-positive/nonpositive convention inside the
test; two overlapping closed hemispheres are not a partition.

This theorem concerns the inverse and its actual image only. It asserts
neither joint partial-Jacobian measurability nor a source, density,
prescribed-boundary conditional, or physical Dirac identity. Empty fibers
are allowed, and the measurable inverse extension is unconstrained off
the image. Scalar fluxes may be appended as passive coordinates later.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTerminalPositionJointInverse

open MeasureTheory HardSphere NativeTerminalPositionMap
open HardSphere.ActualOutputNormal HardSphere.MeasurableNormalReflection
open HardSphere.NativePositionResidualDerivative
open HardSphere.NativePositionResidualJacobian
open HardSphere.NativePositionResidualInjectivity

noncomputable section

/-- The actual outer coordinates: initial phase, signed clocks, terminal
velocity, and the two fixed intrinsic unit-sphere vectors. -/
abbrev Parameters {d : ℕ} (refF refG : CollisionNormal d) :=
  PhasePoint d × (ℝ × ℝ) × Velocity d ×
    (Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1 ×
      Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)

/-- The literal terminal position with all outer coordinates retained. -/
def positionFamily {d : ℕ} (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (p : Parameters refF refG) (v : Velocity d) : Position d :=
  terminalPositionMap n0 refF refG epsilon p.2.1.1 p.2.1.2 p.1 p.2.2.1
    ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
    ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) v

/-- The actual clock-admissible, separated closed-hemisphere branch in
the full parameter/shared-velocity carrier. -/
def separatedDomain {d : ℕ} (epsilon gamma delta : ℝ) (refF refG : CollisionNormal d) :
    Set (Parameters refF refG × Velocity d) :=
  {q | q.1.2.1.2 - q.1.2.1.1 ≠ 0 ∧
    |epsilon / (q.1.2.1.2 - q.1.2.1.1)| * (16 / gamma + 16 / gamma) ≤ delta ∧
    gamma ≤ ‖q.2 - q.1.1.2‖ ∧ gamma ≤ ‖q.1.2.2.1 - q.2‖ ∧
    inner ℝ (refF : Velocity d) (q.2 - q.1.1.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (q.1.2.2.1 - q.2) ≤ 0}

private theorem measurable_positionFamily {d : ℕ} (epsilon : ℝ)
    (n0 refF refG : CollisionNormal d) :
    Measurable (fun q : Parameters refF refG × Velocity d =>
      positionFamily epsilon n0 refF refG q.1 q.2) := by
  have firstVelocity : Measurable (fun q : Parameters refF refG × Velocity d =>
      q.2 - q.1.1.2) := by fun_prop
  have secondVelocity : Measurable (fun q : Parameters refF refG × Velocity d =>
      q.1.2.2.1 - q.2) := by fun_prop
  have thetaF : Measurable (fun q : Parameters refF refG × Velocity d =>
      ((q.1.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)) := by
    fun_prop
  have thetaG : Measurable (fun q : Parameters refF refG × Velocity d =>
      ((q.1.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)) := by
    fun_prop
  have firstNormal := (measurable_outputNormal n0 0).comp firstVelocity
  have secondNormal := (measurable_outputNormal n0 0).comp secondVelocity
  have firstFrame := (measurable_normalReflection refF).comp (firstNormal.prodMk thetaF)
  have secondFrame := (measurable_normalReflection refG).comp (secondNormal.prodMk thetaG)
  have initialPosition : Measurable (fun q : Parameters refF refG × Velocity d =>
      q.1.1.1) := by fun_prop
  have firstClock : Measurable (fun q : Parameters refF refG × Velocity d =>
      q.1.2.1.1) := by fun_prop
  have secondClock : Measurable (fun q : Parameters refF refG × Velocity d =>
      q.1.2.1.2) := by fun_prop
  have radius : Measurable (fun _ : Parameters refF refG × Velocity d => epsilon) :=
    measurable_const
  have assembled := (((initialPosition.add (radius.smul firstFrame)).sub
    (firstClock.smul firstVelocity)).add (radius.smul secondFrame)).sub
      (secondClock.smul secondVelocity)
  exact assembled

/-- The literal joint branch is measurable for all scalar parameters;
positivity and smallness are needed for inversion, not for this fact. -/
theorem measurableSet_separatedDomain {d : ℕ} (epsilon gamma delta : ℝ)
    (refF refG : CollisionNormal d) :
    MeasurableSet (separatedDomain epsilon gamma delta refF refG) := by
  have clocks : Measurable (fun q : Parameters refF refG × Velocity d =>
      q.1.2.1.2 - q.1.2.1.1) := by fun_prop
  have firstVelocity : Measurable (fun q : Parameters refF refG × Velocity d =>
      q.2 - q.1.1.2) := by fun_prop
  have secondVelocity : Measurable (fun q : Parameters refF refG × Velocity d =>
      q.1.2.2.1 - q.2) := by fun_prop
  have firstInner : Measurable (fun q : Parameters refF refG × Velocity d =>
      inner ℝ (refF : Velocity d) (q.2 - q.1.1.2)) := by fun_prop
  have secondInner : Measurable (fun q : Parameters refF refG × Velocity d =>
      inner ℝ (refG : Velocity d) (q.1.2.2.1 - q.2)) := by fun_prop
  exact ((measurableSet_singleton (0 : ℝ)).preimage clocks).compl.inter
    ((measurableSet_le ((measurable_const.div clocks).abs.mul measurable_const)
      measurable_const).inter
    ((measurableSet_le measurable_const firstVelocity.norm).inter
    ((measurableSet_le measurable_const secondVelocity.norm).inter
    ((measurableSet_le firstInner measurable_const).inter
      (measurableSet_le secondInner measurable_const)))))

/-- On the actual measurable separated branch, the full parameter-
preserving position map has measurable image and a jointly measurable
inverse with both literal readbacks. No inverse or source law is supplied. -/
theorem exists_positive_threshold_joint_inverse (d : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
      ∀ (epsilon gamma : ℝ), 0 < gamma →
      ∀ (n0 refF refG : CollisionNormal d),
        let psi := fun q : Parameters refF refG × Velocity d =>
          (q.1, positionFamily epsilon n0 refF refG q.1 q.2)
        let domain := separatedDomain epsilon gamma delta refF refG
        Measurable psi ∧ MeasurableSet domain ∧
          MeasurableEmbedding (domain.domRestrict psi) ∧
          MeasurableSet (psi '' domain) ∧
          ∃ inverse : Parameters refF refG × Position d → Velocity d,
            Measurable inverse ∧
            (∀ (p : Parameters refF refG) (v : Velocity d), (p, v) ∈ domain →
              inverse (p, positionFamily epsilon n0 refF refG p v) = v) ∧
            (∀ (p : Parameters refF refG) (x : Position d), (p, x) ∈ psi '' domain →
              (p, inverse (p, x)) ∈ domain ∧
                positionFamily epsilon n0 refF refG p (inverse (p, x)) = x) := by
  classical
  obtain ⟨delta, deltaPositive, deltaSmall, _⟩ :=
    exists_positive_threshold_abs_det_nativeResidualMap_ge_half d
  refine ⟨delta, deltaPositive, deltaSmall, ?_⟩
  intro epsilon gamma gammaPositive n0 refF refG
  let psi := fun q : Parameters refF refG × Velocity d =>
    (q.1, positionFamily epsilon n0 refF refG q.1 q.2)
  let domain := separatedDomain epsilon gamma delta refF refG
  have measurablePsi : Measurable psi :=
    measurable_fst.prodMk (measurable_positionFamily epsilon n0 refF refG)
  have measurableDomain : MeasurableSet domain :=
    measurableSet_separatedDomain epsilon gamma delta refF refG
  have injective : Set.InjOn psi domain := by
    rintro ⟨p, v⟩ hv ⟨p', v'⟩ hv' equal
    have parametersEqual : p = p' := congrArg Prod.fst equal
    subst p'
    have positionsEqual : positionFamily epsilon n0 refF refG p v =
        positionFamily epsilon n0 refF refG p v' := congrArg Prod.snd equal
    refine congrArg (fun w : Velocity d => (p, w)) ?_
    let terminal : PhasePoint d := (0, p.2.2.1)
    let thetaF : Velocity d :=
      ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
    let thetaG : Velocity d :=
      ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
    let f := nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2
      p.1 terminal thetaF thetaG
    have unitF : ‖thetaF‖ = 1 := by
      change ‖(p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ)‖ = 1
      exact norm_eq_of_mem_sphere p.2.2.2.1
    have unitG : ‖thetaG‖ = 1 := by
      change ‖(p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ)‖ = 1
      exact norm_eq_of_mem_sphere p.2.2.2.2
    have small : |epsilon / (p.2.1.2 - p.2.1.1)| *
        (16 * ‖thetaF‖ / gamma + 16 * ‖thetaG‖ / gamma) < 1 := by
      rw [unitF, unitG, mul_one]
      exact hv.2.1.trans_lt (deltaSmall.trans_lt (by norm_num))
    have residualInjective := injOn_nativeResidualMap_separated_branch
      n0 refF refG epsilon p.2.1.1 p.2.1.2 p.1 terminal thetaF thetaG
      gammaPositive small
    have positionReadback (w : Velocity d) :
        positionFamily epsilon n0 refF refG p w = (p.2.1.2 - p.2.1.1) • f w := by
      simpa only [positionFamily, f, terminal, sub_zero] using
        terminalPositionMap_sub_eq_clock_smul_nativeResidualMap n0 refF refG
          epsilon p.2.1.1 p.2.1.2 hv.1 p.1 terminal thetaF thetaG w
    have scalarEmbedding :
        MeasurableEmbedding (fun z : Velocity d => (p.2.1.2 - p.2.1.1) • z) :=
      measurableEmbedding_const_smul₀ hv.1
    exact residualInjective hv.2.2 hv'.2.2
      (scalarEmbedding.injective ((positionReadback v).symm.trans
        (positionsEqual.trans (positionReadback v'))))
  letI : PolishSpace
      (Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1) :=
    Metric.isClosed_sphere.polishSpace
  letI : PolishSpace
      (Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1) :=
    Metric.isClosed_sphere.polishSpace
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  letI : StandardBorelSpace (Velocity d) := by infer_instance
  letI : StandardBorelSpace
      (Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1) :=
    standardBorel_of_polish
  letI : StandardBorelSpace
      (Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1) :=
    standardBorel_of_polish
  letI : StandardBorelSpace (Parameters refF refG × Velocity d) := by
    dsimp only [Parameters]
    infer_instance
  letI : StandardBorelSpace domain := measurableDomain.standardBorel
  have embedding : MeasurableEmbedding (domain.domRestrict psi) :=
    (measurablePsi.comp measurable_subtype_coe).measurableEmbedding
      (Set.injOn_iff_injective.mp injective)
  have imageMeasurable : MeasurableSet (psi '' domain) := by
    rw [← Set.range_domRestrict]
    exact embedding.measurableSet_range
  obtain ⟨inverse, inverseMeasurable, inverseEq⟩ :=
    embedding.exists_measurable_extend
      (measurable_snd.comp measurable_subtype_coe :
        Measurable (fun q : domain => (q : Parameters refF refG × Velocity d).2))
      (fun _ => inferInstance)
  have leftReadback (p : Parameters refF refG) (v : Velocity d)
      (hv : (p, v) ∈ domain) :
      inverse (p, positionFamily epsilon n0 refF refG p v) = v :=
    congrFun inverseEq ⟨(p, v), hv⟩
  refine ⟨measurablePsi, measurableDomain, embedding, imageMeasurable,
    inverse, inverseMeasurable, leftReadback, ?_⟩
  rintro p x ⟨⟨p', v⟩, hv, equal⟩
  have parametersEqual : p' = p := congrArg Prod.fst equal
  subst p'
  have positionEqual : positionFamily epsilon n0 refF refG p v = x :=
    congrArg Prod.snd equal
  subst x
  rw [leftReadback p v hv]
  exact ⟨hv, rfl⟩

end

end Boltzmann.Molecule.NativeTerminalPositionJointInverse
