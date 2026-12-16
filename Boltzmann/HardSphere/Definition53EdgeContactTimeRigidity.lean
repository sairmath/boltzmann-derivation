module

public import Boltzmann.HardSphere.Definition53ComposedEdgeVirtualPhaseContact
public import Boltzmann.Molecule.Proposition104NoTwoOvSegments

/-!
# Rigidity of actual Definition-5.3 edge-contact times

The exact composed-trajectory phase readers identify the two actual edge
pieces with their own affine virtual phases. The Euclidean two-contact
kernel then shows that distinct pre-collision times force equal velocities.
Consequently an explicit nonzero relative velocity gives uniqueness.

The remaining equal-velocity case is retained, not discarded: after two
different contacts, every time in the original closed layer window AND both
original edge-piece carriers is a contact. Nothing is asserted outside those
carriers. No almost-everywhere exclusion, choice independence without a
nondegeneracy premise, first-contact assumption or union-flow identity occurs.

Source: Definition 5.3(3), Remark 5.4, and the Euclidean argument in
Proposition 10.4(2), including its R^d scope and footnote 11.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Two distinct actual edge-contact times force equality of the velocities
of the SAME two genuine edge pieces. The incoming sign remains non-strict. -/
theorem definition53EdgePrecollisionAt_virtualVelocities_eq_of_time_ne
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    {firstTime secondTime : ℝ≥0}
    (hfirst : Definition53EdgePrecollisionAt context firstEdge secondEdge firstTime)
    (hsecond : Definition53EdgePrecollisionAt context firstEdge secondEdge secondTime)
    (hne : firstTime ≠ secondTime) :
    Boltzmann.velocity (context.firstEdgePiece firstEdge).virtualPhase =
      Boltzmann.velocity (context.secondEdgePiece secondEdge).virtualPhase := by
  obtain ⟨firstNormal, hfirstNormal⟩ :=
    definition53EdgePrecollisionAt_precollisional_virtualPhases
      context firstEdge secondEdge hfirst
  obtain ⟨secondNormal, hsecondNormal⟩ :=
    definition53EdgePrecollisionAt_precollisional_virtualPhases
      context firstEdge secondEdge hsecond
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htime : (firstTime : ℝ) < (secondTime : ℝ) := by exact_mod_cast hlt
    exact relativeVelocity_eq_zero_of_two_affine_contacts
      hdimension hepsilon htime hfirstNormal.1 hsecondNormal
  · have htime : (secondTime : ℝ) < (firstTime : ℝ) := by exact_mod_cast hgt
    exact relativeVelocity_eq_zero_of_two_affine_contacts
      hdimension hepsilon htime hsecondNormal.1 hfirstNormal

/-- An explicit nonzero relative velocity of the actual two edge pieces
makes their pre-collision time unique; no first-time premise is required. -/
theorem definition53EdgePrecollisionAt_time_unique_of_virtualVelocities_ne
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    {firstTime secondTime : ℝ≥0}
    (hfirst : Definition53EdgePrecollisionAt context firstEdge secondEdge firstTime)
    (hsecond : Definition53EdgePrecollisionAt context firstEdge secondEdge secondTime)
    (hvelocity : Boltzmann.velocity (context.firstEdgePiece firstEdge).virtualPhase ≠
      Boltzmann.velocity (context.secondEdgePiece secondEdge).virtualPhase) :
    firstTime = secondTime := by
  by_contra hne
  exact hvelocity
    (definition53EdgePrecollisionAt_virtualVelocities_eq_of_time_ne
      hdimension hepsilon context firstEdge secondEdge hfirst hsecond hne)

private theorem precollisional_freeTransport_of_equal_velocity
    {first second : Boltzmann.PhasePoint d} {firstTime secondTime : ℝ}
    (hvelocity : Boltzmann.velocity first = Boltzmann.velocity second)
    (hcontact : Precollisional epsilon
      (Kinetic.freeTransport firstTime first)
      (Kinetic.freeTransport firstTime second)) :
    Precollisional epsilon
      (Kinetic.freeTransport secondTime first)
      (Kinetic.freeTransport secondTime second) := by
  obtain ⟨normal, hnormal⟩ := hcontact
  have hvelocity' : first.2 = second.2 := hvelocity
  have hposition :
      (first.1 + secondTime • first.2) - (second.1 + secondTime • second.2) =
        (first.1 + firstTime • first.2) - (second.1 + firstTime • second.2) := by
    rw [hvelocity']
    abel
  refine ⟨normal, ⟨?_, hnormal.1.2⟩, ?_⟩
  · exact hposition.trans hnormal.1.1
  · simp only [Kinetic.freeTransport, Boltzmann.velocity, hvelocity',
      collisionCoefficient, sub_self, inner_zero_left, le_refl]

/-- The persistent-contact branch is exact on the ORIGINAL closed window
and the intersection of BOTH ORIGINAL piece carriers. It is not removed as
negligible, and it gives no contact outside those carriers. -/
theorem definition53EdgePrecollisionAt_iff_carriers_of_two_distinct_contacts
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    {firstTime secondTime : ℝ≥0}
    (hfirst : Definition53EdgePrecollisionAt context firstEdge secondEdge firstTime)
    (hsecond : Definition53EdgePrecollisionAt context firstEdge secondEdge secondTime)
    (hne : firstTime ≠ secondTime) (time : ℝ≥0) :
    Definition53EdgePrecollisionAt context firstEdge secondEdge time ↔
      time ∈ Set.Icc 0 tau ∧
        time ∈ (context.firstEdgePiece firstEdge).times ∧
        time ∈ (context.secondEdgePiece secondEdge).times := by
  have hvelocity :=
    definition53EdgePrecollisionAt_virtualVelocities_eq_of_time_ne
      hdimension hepsilon context firstEdge secondEdge hfirst hsecond hne
  have haffine := definition53EdgePrecollisionAt_precollisional_virtualPhases
    context firstEdge secondEdge hfirst
  constructor
  · intro hcontact
    exact ⟨hcontact.1, hcontact.2.1, hcontact.2.2.1⟩
  · rintro ⟨hwindow, hfirstPiece, hsecondPiece⟩
    apply (definition53EdgePrecollisionAt_iff_freeTransport_virtualPhases
      context firstEdge secondEdge time).mpr
    exact ⟨hwindow, hfirstPiece, hsecondPiece,
      precollisional_freeTransport_of_equal_velocity hvelocity haffine⟩

end

end Boltzmann.HardSphere
