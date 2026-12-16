module

public import Boltzmann.Kinetic.PaperSolution

/-!
# Total mass and its behaviour under free transport

Milestone M3 asks for nonnegativity, integrability and mass conservation of the
selected solution.  This file addresses the first and part of the third, and is
explicit about which parts are content and which are not.

Nonnegativity is not a theorem here, and writing one would be a shell.  A
density in this development has type `PhasePoint d → ℝ≥0∞`, so its values are
nonnegative by typing; there is no proposition left to prove.  That is a
consequence of the representation choice, recorded here so that the absence of a
nonnegativity lemma is not mistaken for an omission.

Mass conservation splits into a transport half and a collision half.  The
transport half is proved: total mass is invariant under free transport, which
follows from the measure preservation established earlier.  The collision half
would need the gain and loss integrals to have equal totals, which is the
collisional symmetry of the hard-sphere kernel; the library does not have that,
and it is not assumed here.  So no statement of the form `mass at time t = mass
at time 0` appears in this file.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The total mass of a phase density. -/
def totalMass (f : NonnegativePhaseDensity d) : ℝ≥0∞ :=
  ∫⁻ z : Boltzmann.PhasePoint d, f z ∂volume

/-- Free transport preserves total mass.

This is the transport half of mass conservation, and it is exactly the earlier
measure-preservation result read through the lower Lebesgue integral. -/
theorem totalMass_transportDensity (t : ℝ) {g : NonnegativePhaseDensity d}
    (hg : Measurable g) :
    totalMass (transportDensity t g) = totalMass g :=
  (measurePreserving_freeTransport (d := d) (-t)).lintegral_comp hg

/-- Transporting preserves measurability, so the mass identity can be iterated
along the flow. -/
theorem measurable_transportDensity (t : ℝ) {g : NonnegativePhaseDensity d}
    (hg : Measurable g) : Measurable (transportDensity t g) :=
  hg.comp (measurable_freeTransport (-t))

/-- Total mass is monotone in the density, which is all the extended-nonnegative
values give for free. -/
theorem totalMass_mono {f g : NonnegativePhaseDensity d} (h : ∀ z, f z ≤ g z) :
    totalMass f ≤ totalMass g :=
  lintegral_mono h


/-- Free transport as a measurable equivalence of phase space. -/
def freeTransportMeasurableEquiv (t : ℝ) :
    Boltzmann.PhasePoint d ≃ᵐ Boltzmann.PhasePoint d where
  toEquiv := freeTransportEquiv t
  measurable_toFun := measurable_freeTransport t
  measurable_invFun := measurable_freeTransport (-t)

/-- The real-valued analogue of mass invariance under transport: the Bochner
integral of a transported density equals that of the density.

Unlike the extended-nonnegative version this needs no measurability hypothesis,
because the change of variables goes through a measurable embedding. -/
theorem integral_transportDensity_toReal (t : ℝ)
    (g : NonnegativePhaseDensity d) :
    (∫ z : Boltzmann.PhasePoint d, (transportDensity t g z).toReal ∂volume) =
      ∫ z : Boltzmann.PhasePoint d, (g z).toReal ∂volume :=
  MeasurePreserving.integral_comp (measurePreserving_freeTransport (-t))
    (freeTransportMeasurableEquiv (-t)).measurableEmbedding
    (fun z ↦ (g z).toReal)

end

end Boltzmann.Kinetic
