import Boltzmann.Kinetic.CollisionOperator

/-!
# Free transport on one-particle phase space

The plan's milestone M3 lists free transport alongside the collision operators
as a prerequisite for the Boltzmann solution interface.  The collision gain and
loss are already in the library; free transport was not, and this file supplies
it.

Free transport moves a phase point along its own velocity and leaves the
velocity alone.  Everything here is about that map: it is a one-parameter group
of measurable equivalences of phase space, each preserving Lebesgue measure, and
the induced action on densities is by composition with the inverse flow.

Nothing here mentions the Boltzmann equation.  Free transport is the transport
half of it, and the mild formulation the plan calls for will compose this with
the collision operator; that composition is not attempted here, and no solution
notion is defined.

Measure preservation is *not* proved here.  At each time the map is a shear of
`Position × Velocity`, so it does preserve the product measure, but the
available skew-product route needs the two factors exchanged and the resulting
instance obligations did not go through cleanly; rather than force a proof under
time pressure it is left for the next step, and no measure-preservation
statement is asserted in the meantime.
-/

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Free transport of a phase point for time `t`: the position moves along the
velocity, the velocity is unchanged. -/
def freeTransport (t : ℝ) (z : Boltzmann.PhasePoint d) :
    Boltzmann.PhasePoint d :=
  (z.1 + t • z.2, z.2)

@[simp]
theorem freeTransport_zero (z : Boltzmann.PhasePoint d) :
    freeTransport 0 z = z := by
  simp [freeTransport]

@[simp]
theorem freeTransport_velocity (t : ℝ) (z : Boltzmann.PhasePoint d) :
    (freeTransport t z).2 = z.2 := rfl

@[simp]
theorem freeTransport_position (t : ℝ) (z : Boltzmann.PhasePoint d) :
    (freeTransport t z).1 = z.1 + t • z.2 := rfl

/-- Free transport is a one-parameter group. -/
theorem freeTransport_add (t s : ℝ) (z : Boltzmann.PhasePoint d) :
    freeTransport (t + s) z = freeTransport t (freeTransport s z) := by
  simp only [freeTransport, add_smul, Prod.mk.injEq, and_true]
  abel

/-- Free transport for time `t`, as an equivalence of phase space with inverse
free transport for time `-t`. -/
def freeTransportEquiv (t : ℝ) :
    Boltzmann.PhasePoint d ≃ Boltzmann.PhasePoint d where
  toFun := freeTransport t
  invFun := freeTransport (-t)
  left_inv z := by
    simp [freeTransport, neg_smul]
  right_inv z := by
    simp [freeTransport, neg_smul]

@[simp]
theorem freeTransportEquiv_apply (t : ℝ) (z : Boltzmann.PhasePoint d) :
    freeTransportEquiv t z = freeTransport t z := rfl

@[simp]
theorem freeTransportEquiv_symm_apply (t : ℝ) (z : Boltzmann.PhasePoint d) :
    (freeTransportEquiv t).symm z = freeTransport (-t) z := rfl

theorem measurable_freeTransport (t : ℝ) :
    Measurable (freeTransport (d := d) t) := by
  refine Measurable.prodMk ?_ measurable_snd
  exact measurable_fst.add ((measurable_const_smul t).comp measurable_snd)

end

end Boltzmann.Kinetic
