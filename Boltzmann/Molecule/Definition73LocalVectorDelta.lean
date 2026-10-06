module

public import Boltzmann.Molecule.Layering
public import Boltzmann.Kinetic.FreeTransport

/-!
# Definition 7.3: local vector-Dirac factors

This file formalizes only the vector constraints and the incoming flux in
Definition 7.3(2), equations (7.3)--(7.4), on paper p.64.  The input time is
the literal real collision/overlap time.  At fixed incoming edge phases and
time, the four vector Dirac factors are represented by an explicit
deterministic kernel on the two outgoing edge phases.

The scalar radial contact Dirac, its time change of variables, products over
atoms, the global associated distribution, the operator `I_M`, equation
(7.15), and Proposition 7.5 are not asserted here.  In particular, the
flux-weighted kernel below is not the complete distribution `Delta_n`.
-/

@[expose] public section

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-! ## Exact solutions of the four vector constraints -/

/-- The normal in (7.3)--(7.4), computed at the literal real event time from
the incoming virtual time-zero positions.  It is a unit vector only on the
positive-diameter contact surface. -/
def definition73ContactNormal {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) : Velocity d :=
  epsilon⁻¹ • (p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2))

/-- At fixed diameter, the source normal is jointly continuous in the real
event time and the two incoming phases. -/
theorem continuous_definition73ContactNormal {d : ℕ} (epsilon : ℝ) :
    Continuous (definition73ContactNormal (d := d) epsilon) := by
  unfold definition73ContactNormal
  fun_prop

/-- Actual positive-radius contact, rather than a separate unit-normal
premise, normalizes the normal appearing in (7.3)--(7.4). -/
theorem norm_definition73ContactNormal {d : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (p : ℝ × (PhasePoint d × PhasePoint d))
    (hcontact : ‖p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)‖ = epsilon) :
    ‖definition73ContactNormal epsilon p‖ = 1 := by
  rw [definition73ContactNormal, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hepsilon, hcontact, inv_mul_cancel₀ hepsilon.ne']

/-- The exact two outgoing edge phases forced by the four vector constraints
in (7.3) for a C-atom and in (7.4) for an O-atom.  The two slots retain the
chosen serial pairing of bottom and top edges. -/
def definition73SerialOutput {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) : PhasePoint d × PhasePoint d :=
  match kind with
  | .C =>
      let w := definition73ContactNormal epsilon p
      let v' := HardSphere.postVelocity p.2.1.2 p.2.2.2 w
      let v₂' := HardSphere.postPartnerVelocity p.2.1.2 p.2.2.2 w
      ((p.2.1.1 + p.1 • (p.2.1.2 - v'), v'),
        (p.2.2.1 + p.1 • (p.2.2.2 - v₂'), v₂'))
  | .O => p.2

/-- The virtual outgoing phases are jointly continuous at fixed kind and
diameter. -/
theorem continuous_definition73SerialOutput {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) :
    Continuous (definition73SerialOutput (d := d) kind epsilon) := by
  cases kind <;> unfold definition73SerialOutput
  · unfold HardSphere.postVelocity HardSphere.postPartnerVelocity
      HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  · fun_prop

/-- For a C-atom, transport of the constructed outgoing virtual phases to the
real event time gives the incoming contact positions and the hard-sphere
post-collisional velocities from equation (1.14). -/
theorem definition73SerialOutput_collision_geometry {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    let q := definition73SerialOutput .C epsilon p
    let w := definition73ContactNormal epsilon p
    Kinetic.freeTransport p.1 q.1 =
      ((Kinetic.freeTransport p.1 p.2.1).1,
        HardSphere.postVelocity p.2.1.2 p.2.2.2 w) ∧
    Kinetic.freeTransport p.1 q.2 =
      ((Kinetic.freeTransport p.1 p.2.2).1,
        HardSphere.postPartnerVelocity p.2.1.2 p.2.2.2 w) := by
  dsimp [definition73SerialOutput, Kinetic.freeTransport]
  constructor <;> congr 1 <;> module

/-- The four vector-Dirac zero equations in (7.3) have exactly the constructed
outgoing pair as their solution.  This equivalence does not include the scalar
radial contact constraint or the incoming-flux factor. -/
theorem definition73_collision_constraints_iff {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) (q : PhasePoint d × PhasePoint d) :
    let w := definition73ContactNormal epsilon p
    let a := HardSphere.collisionCoefficient p.2.1.2 p.2.2.2 w
    (q.1.1 - p.2.1.1 + p.1 • (q.1.2 - p.2.1.2) = 0 ∧
      q.2.1 - p.2.2.1 + p.1 • (q.2.2 - p.2.2.2) = 0 ∧
      q.1.2 - p.2.1.2 + a • w = 0 ∧
      q.2.2 - p.2.2.2 - a • w = 0) ↔
      q = definition73SerialOutput .C epsilon p := by
  dsimp only
  constructor
  · rintro ⟨hx₁, hx₂, hv₁, hv₂⟩
    have h₁ : q.1.2 = HardSphere.postVelocity p.2.1.2 p.2.2.2
        (definition73ContactNormal epsilon p) := by
      unfold HardSphere.postVelocity
      calc
        q.1.2 = (q.1.2 - p.2.1.2 + HardSphere.collisionCoefficient
            p.2.1.2 p.2.2.2 (definition73ContactNormal epsilon p) •
              definition73ContactNormal epsilon p) +
            (p.2.1.2 - HardSphere.collisionCoefficient p.2.1.2 p.2.2.2
              (definition73ContactNormal epsilon p) •
                definition73ContactNormal epsilon p) := by abel
        _ = _ := by rw [hv₁]; simp
    have h₂ : q.2.2 = HardSphere.postPartnerVelocity p.2.1.2 p.2.2.2
        (definition73ContactNormal epsilon p) := by
      unfold HardSphere.postPartnerVelocity
      calc
        q.2.2 = (q.2.2 - p.2.2.2 - HardSphere.collisionCoefficient
            p.2.1.2 p.2.2.2 (definition73ContactNormal epsilon p) •
              definition73ContactNormal epsilon p) +
            (p.2.2.2 + HardSphere.collisionCoefficient p.2.1.2 p.2.2.2
              (definition73ContactNormal epsilon p) •
                definition73ContactNormal epsilon p) := by abel
        _ = _ := by rw [hv₂]; simp
    apply Prod.ext <;> apply Prod.ext
    · dsimp [definition73SerialOutput]
      rw [h₁] at hx₁
      calc
        q.1.1 = (q.1.1 - p.2.1.1 + p.1 •
            (HardSphere.postVelocity p.2.1.2 p.2.2.2
              (definition73ContactNormal epsilon p) - p.2.1.2)) +
            (p.2.1.1 + p.1 • (p.2.1.2 - HardSphere.postVelocity
              p.2.1.2 p.2.2.2 (definition73ContactNormal epsilon p))) := by module
        _ = _ := by rw [hx₁]; simp
    · exact h₁
    · dsimp [definition73SerialOutput]
      rw [h₂] at hx₂
      calc
        q.2.1 = (q.2.1 - p.2.2.1 + p.1 •
            (HardSphere.postPartnerVelocity p.2.1.2 p.2.2.2
              (definition73ContactNormal epsilon p) - p.2.2.2)) +
            (p.2.2.1 + p.1 • (p.2.2.2 - HardSphere.postPartnerVelocity
              p.2.1.2 p.2.2.2 (definition73ContactNormal epsilon p))) := by module
        _ = _ := by rw [hx₂]; simp
    · exact h₂
  · rintro rfl
    dsimp [definition73SerialOutput, HardSphere.postVelocity,
      HardSphere.postPartnerVelocity]
    constructor
    · module
    constructor
    · module
    constructor <;> module

/-- The four vector constraints in (7.4) force literal incoming/outgoing
equality in each of the two chosen serial slots. -/
theorem definition73_overlap_constraints_iff {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) (q : PhasePoint d × PhasePoint d) :
    (q.1.1 - p.2.1.1 = 0 ∧ q.2.1 - p.2.2.1 = 0 ∧
      q.1.2 - p.2.1.2 = 0 ∧ q.2.2 - p.2.2.2 = 0) ↔
      q = definition73SerialOutput .O epsilon p := by
  simp only [sub_eq_zero, definition73SerialOutput, Prod.ext_iff]
  tauto

/-! ## Lebesgue normalization and deterministic vector kernel -/

private theorem measurePreserving_serialResidual {d : ℕ} (t : ℝ)
    (z : PhasePoint d) (v' : Velocity d) :
    MeasurePreserving (fun q : PhasePoint d =>
      (q.1 - z.1 + t • (q.2 - z.2), q.2 - v')) volume volume := by
  have htrans : MeasurePreserving
      (Prod.map (fun x : Position d => x + -(z.1 + t • z.2))
        (fun v : Velocity d => v + -v'))
      (volume : Measure (PhasePoint d)) volume :=
    (measurePreserving_add_right (volume : Measure (Position d))
      (-(z.1 + t • z.2))).prod
      (measurePreserving_add_right (volume : Measure (Velocity d)) (-v'))
  have h := htrans.comp (Kinetic.measurePreserving_freeTransport t)
  convert h using 1
  funext q
  apply Prod.ext <;> dsimp [Function.comp_def, Prod.map, Kinetic.freeTransport] <;> module

/-- Changing the two outgoing phases to the four vector residuals in (7.3)
preserves their full Lebesgue volume.  Thus these vector factors introduce no
Jacobian.  This theorem makes no assertion about the scalar radial/time
factor. -/
theorem measurePreserving_definition73CollisionResidual {d : ℕ}
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    let w := definition73ContactNormal epsilon p
    let a := HardSphere.collisionCoefficient p.2.1.2 p.2.2.2 w
    MeasurePreserving (fun q : PhasePoint d × PhasePoint d =>
      ((q.1.1 - p.2.1.1 + p.1 • (q.1.2 - p.2.1.2),
          q.1.2 - p.2.1.2 + a • w),
        (q.2.1 - p.2.2.1 + p.1 • (q.2.2 - p.2.2.2),
          q.2.2 - p.2.2.2 - a • w))) volume volume := by
  have h := (measurePreserving_serialResidual p.1 p.2.1
    (HardSphere.postVelocity p.2.1.2 p.2.2.2
      (definition73ContactNormal epsilon p))).prod
    (measurePreserving_serialResidual p.1 p.2.2
      (HardSphere.postPartnerVelocity p.2.1.2 p.2.2.2
        (definition73ContactNormal epsilon p)))
  convert h using 1 <;> first
    | rfl
    | (funext q
       dsimp [Prod.map, HardSphere.postVelocity, HardSphere.postPartnerVelocity]
       apply Prod.ext <;> apply Prod.ext <;> first | rfl | module)

/-- Changing the two outgoing phases to the four vector residuals in (7.4)
also preserves full Lebesgue volume.  This records the normalization of the
overlap vector factors independently of the collision calculation. -/
theorem measurePreserving_definition73OverlapResidual {d : ℕ}
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    MeasurePreserving (fun q : PhasePoint d × PhasePoint d =>
      ((q.1.1 - p.2.1.1, q.1.2 - p.2.1.2),
        (q.2.1 - p.2.2.1, q.2.2 - p.2.2.2))) volume volume := by
  have h := (measurePreserving_serialResidual 0 p.2.1 p.2.1.2).prod
    (measurePreserving_serialResidual 0 p.2.2 p.2.2.2)
  convert h using 1 <;> first
    | rfl
    | (funext q
       apply Prod.ext <;> apply Prod.ext <;>
         dsimp [Prod.map] <;> module)

/-- A genuine measure kernel representing the four vector Dirac factors
alone.  The scalar radial contact distribution is intentionally absent. -/
def definition73VectorDiracKernel {d : ℕ} (kind : AtomKind) (epsilon : ℝ) :
    Kernel (ℝ × (PhasePoint d × PhasePoint d)) (PhasePoint d × PhasePoint d) :=
  Kernel.deterministic (definition73SerialOutput kind epsilon)
    (continuous_definition73SerialOutput kind epsilon).measurable

/-- Exact four-factor product normalization.  There is no sphere-area or
diameter factor hidden in these vector Dirac factors. -/
theorem definition73VectorDiracKernel_eq_four_diracs {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    let q := definition73SerialOutput kind epsilon p
    definition73VectorDiracKernel kind epsilon p =
      ((Measure.dirac q.1.1).prod (Measure.dirac q.1.2)).prod
        ((Measure.dirac q.2.1).prod (Measure.dirac q.2.2)) := by
  simp [definition73VectorDiracKernel, Kernel.deterministic_apply,
    Measure.dirac_prod_dirac]

/-- The local vector kernel has mass exactly one at every real event time and
every incoming phase pair. -/
theorem definition73VectorDiracKernel_univ {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73VectorDiracKernel kind epsilon p Set.univ = 1 := by
  simp [definition73VectorDiracKernel, Kernel.deterministic_apply]

/-- Integrating a nonnegative test function against the four vector factors
performs exactly the chosen serial update. -/
theorem lintegral_definition73VectorDiracKernel {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d))
    (Q : PhasePoint d × PhasePoint d → ℝ≥0∞) :
    ∫⁻ q, Q q ∂definition73VectorDiracKernel kind epsilon p =
      Q (definition73SerialOutput kind epsilon p) := by
  exact Kernel.lintegral_deterministic _

/-! ## The printed incoming negative-part flux -/

/-- The negative part `[(v₁-v₂) dot omega]_-` printed in (7.3)--(7.4),
not the positive-part Boltzmann kernel and not an absolute-value replacement
away from the incoming contact branch. -/
def definition73IncomingFlux {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) : ℝ≥0∞ :=
  ENNReal.ofReal (-min (HardSphere.collisionCoefficient p.2.1.2 p.2.2.2
    (definition73ContactNormal epsilon p)) 0)

private theorem measurable_incomingFlux {d : ℕ} (epsilon : ℝ) :
    Measurable (definition73IncomingFlux (d := d) epsilon) := by
  unfold definition73IncomingFlux HardSphere.collisionCoefficient
    definition73ContactNormal
  fun_prop

/-- Weighting by the printed incoming flux gives a measurable local kernel.
It still omits the scalar radial contact Dirac and all integration in time. -/
def definition73FluxVectorKernel {d : ℕ} (kind : AtomKind) (epsilon : ℝ) :
    Kernel (ℝ × (PhasePoint d × PhasePoint d)) (PhasePoint d × PhasePoint d) where
  toFun p := definition73IncomingFlux epsilon p •
    definition73VectorDiracKernel kind epsilon p
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (measurable_incomingFlux epsilon).mul
      ((definition73VectorDiracKernel kind epsilon).measurable_coe hs)

/-- The total mass is the finite printed incoming flux.  This is neither a
probability normalization nor the mass of a complete collision event. -/
theorem definition73FluxVectorKernel_mass {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73FluxVectorKernel kind epsilon p Set.univ =
      definition73IncomingFlux epsilon p ∧
    definition73FluxVectorKernel kind epsilon p Set.univ ≠ ⊤ := by
  change (definition73IncomingFlux epsilon p •
    definition73VectorDiracKernel kind epsilon p) Set.univ = _ ∧ _
  simp [Measure.smul_apply, definition73VectorDiracKernel_univ,
    definition73FluxVectorKernel, definition73IncomingFlux]

/-- Exact nonnegative test-function evaluation of the flux-weighted vector
factors.  No scalar radial/time identity or integrability assertion is used. -/
theorem lintegral_definition73FluxVectorKernel {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d))
    (Q : PhasePoint d × PhasePoint d → ℝ≥0∞) :
    ∫⁻ q, Q q ∂definition73FluxVectorKernel kind epsilon p =
      definition73IncomingFlux epsilon p *
        Q (definition73SerialOutput kind epsilon p) := by
  change ∫⁻ q, Q q ∂(definition73IncomingFlux epsilon p •
    definition73VectorDiracKernel kind epsilon p) = _
  rw [lintegral_smul_measure, lintegral_definition73VectorDiracKernel]
  rfl

end

end Boltzmann.Molecule
