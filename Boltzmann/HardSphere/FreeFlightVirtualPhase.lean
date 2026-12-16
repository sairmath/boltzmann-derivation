module

public import Boltzmann.HardSphere.FreeFlight
public import Boltzmann.Kinetic.FreeTransport

/-!
# The exact virtual time-zero phase of a free-flight particle

Locked source: arXiv:2408.07818v3, equation (1.3) and the linear pieces in
Definitions 3.7--3.8, used for the associated variables in Definition 7.3.

The existing `ParticleFreeFlightOn` witness specifies a constant actual
velocity and a position intercept with that same velocity as slope. Their
ordered pair is therefore a genuine virtual time-zero phase: its existing
`Kinetic.freeTransport` orbit equals the actual trajectory at every time in
the supplied carrier. An explicit equivalence proves that this orbit
representation is neither weaker nor stronger than the original predicate.

On a nonempty carrier the phase is unique and can be recovered by applying
free transport for the negative of any carrier time to the actual path
value. A singleton carrier suffices, since both position and velocity are
observed. On an empty carrier a witness still provides a phase, but no
uniqueness or canonical-value claim is made.

The trajectory remains on its original nonnegative real time carrier and
all particle/dimension indices are unchanged. The virtual time-zero phase
need not be the actual path value at zero unless zero belongs to the
carrier. No trajectory existence, collision, one-sided limit, admissibility,
or molecular associated-variable identity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- The exact existing free-flight predicate is equivalent to an orbit of
the existing phase-space free transport, on the same time set. -/
theorem particleFreeFlightOn_iff_exists_freeTransport
    {d N : ℕ} {γ : RawTrajectory d N} {i : Fin N} {s : Set ℝ≥0} :
    ParticleFreeFlightOn γ i s ↔
      ∃ phase : Boltzmann.PhasePoint d,
        Set.EqOn (fun t ↦ γ t i)
          (fun t ↦ Boltzmann.Kinetic.freeTransport (t : ℝ) phase) s := by
  constructor
  · rintro ⟨x₀, v, hx, hv⟩
    refine ⟨(x₀, v), ?_⟩
    intro t ht
    apply Prod.ext
    · exact hx ht
    · exact hv ht
  · rintro ⟨phase, hphase⟩
    refine ⟨phase.1, phase.2, ?_, ?_⟩
    · intro t ht
      exact congrArg Prod.fst (hphase ht)
    · intro t ht
      simpa only [Boltzmann.Kinetic.freeTransport, trajectoryVelocity,
        Boltzmann.velocity] using
        congrArg Prod.snd (hphase ht)

namespace ParticleFreeFlightOn

variable {d N : ℕ} {γ : RawTrajectory d N} {i : Fin N} {s : Set ℝ≥0}

/-- Every actual free-flight witness supplies an exact time-zero phase,
without needing an assumed affine formula or a nonempty time set. -/
theorem exists_freeTransport (h : ParticleFreeFlightOn γ i s) :
    ∃ phase : Boltzmann.PhasePoint d,
      Set.EqOn (fun t ↦ γ t i)
        (fun t ↦ Boltzmann.Kinetic.freeTransport (t : ℝ) phase) s :=
  particleFreeFlightOn_iff_exists_freeTransport.mp h

/-- A virtual phase chosen from the actual free-flight witness. Its value
is forced by any carrier time, so on nonempty carriers it is not an
additional choice of physical data. -/
def virtualPhase (h : ParticleFreeFlightOn γ i s) : Boltzmann.PhasePoint d :=
  Classical.choose h.exists_freeTransport

/-- At every carrier time the actual path equals free transport of the
virtual time-zero phase, with the actual velocity retained. -/
theorem eq_freeTransport_virtualPhase (h : ParticleFreeFlightOn γ i s)
    {t : ℝ≥0} (ht : t ∈ s) :
    γ t i = Boltzmann.Kinetic.freeTransport (t : ℝ) h.virtualPhase :=
  Classical.choose_spec h.exists_freeTransport ht

/-- Every actual carrier value recovers the same virtual phase by inverse
free transport. No neighborhood, second time, or positive time is needed. -/
theorem virtualPhase_eq_freeTransport_neg (h : ParticleFreeFlightOn γ i s)
    {t : ℝ≥0} (ht : t ∈ s) :
    h.virtualPhase = Boltzmann.Kinetic.freeTransport (-(t : ℝ)) (γ t i) := by
  have hback := congrArg (Boltzmann.Kinetic.freeTransport (-(t : ℝ)))
    (h.eq_freeTransport_virtualPhase ht)
  simpa only [← Boltzmann.Kinetic.freeTransport_add, neg_add_cancel,
    Boltzmann.Kinetic.freeTransport_zero] using hback.symm

/-- The exact orbit phase is unique on every nonempty carrier, including a
singleton: one phase-space value already fixes the inverse free transport. -/
theorem existsUnique_freeTransport (h : ParticleFreeFlightOn γ i s)
    (hs : s.Nonempty) :
    ∃! phase : Boltzmann.PhasePoint d,
      Set.EqOn (fun t ↦ γ t i)
        (fun t ↦ Boltzmann.Kinetic.freeTransport (t : ℝ) phase) s := by
  obtain ⟨t, ht⟩ := hs
  refine ⟨h.virtualPhase, (fun _ htime ↦ h.eq_freeTransport_virtualPhase htime), ?_⟩
  intro phase hphase
  apply (Boltzmann.Kinetic.freeTransportEquiv (t : ℝ)).injective
  exact (hphase ht).symm.trans (h.eq_freeTransport_virtualPhase ht)

end ParticleFreeFlightOn

end

end Boltzmann.HardSphere
