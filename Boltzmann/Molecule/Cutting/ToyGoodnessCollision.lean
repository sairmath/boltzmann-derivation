module

public import Boltzmann.Molecule.Cutting.ToyGoodnessTopVelocity

/-!
# Incoming collision strength supplies the outgoing goodness gap

The existing hard-sphere collision rule reverses the normal relative
velocity. For the actual unit contact normal, Cauchy--Schwarz therefore
bounds the negative incoming collision coefficient by the distance between
the two outgoing velocities. The original Definition 7.3 serial output and
branch presentation transfer this bound to every pair of distinct actual
top-port edges, including the reversed order of the pair.

The support-level result keeps the presentation, original reader, event
time, contact normal, serial equation, and coefficient lower bound explicit.
Regularity alone is not used to infer a quantitative collision-strength
bound. No collision state or physical support is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- At an actual unit contact normal, the original C serial output has
velocity distance at least the negative incoming collision coefficient. -/
theorem toy_definition73SerialOutput_velocity_distance_ge_neg_coefficient
    {d : ℕ} (epsilon : ℝ) (input : ℝ × (PhasePoint d × PhasePoint d))
    (hunit : ‖definition73ContactNormal epsilon input‖ = 1) :
    -HardSphere.collisionCoefficient input.2.1.2 input.2.2.2
        (definition73ContactNormal epsilon input) ≤
      dist (definition73SerialOutput .C epsilon input).1.2
        (definition73SerialOutput .C epsilon input).2.2 := by
  let w := definition73ContactNormal epsilon input
  have hw : ‖w‖ = 1 := hunit
  change -HardSphere.collisionCoefficient input.2.1.2 input.2.2.2 w ≤
    dist (HardSphere.postVelocity input.2.1.2 input.2.2.2 w)
      (HardSphere.postPartnerVelocity input.2.1.2 input.2.2.2 w)
  calc
    -HardSphere.collisionCoefficient input.2.1.2 input.2.2.2 w =
        HardSphere.collisionCoefficient
          (HardSphere.postVelocity input.2.1.2 input.2.2.2 w)
          (HardSphere.postPartnerVelocity input.2.1.2 input.2.2.2 w) w :=
      (HardSphere.collisionCoefficient_post _ _ _ hunit).symm
    _ ≤ _ := by
      simpa only [HardSphere.collisionCoefficient, hw, mul_one, dist_eq_norm]
        using real_inner_le_norm
          (HardSphere.postVelocity input.2.1.2 input.2.2.2 w -
            HardSphere.postPartnerVelocity input.2.1.2 input.2.2.2 w) w

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-- The same bound holds for every ordered pair of distinct actual top
edges of this atom. Presentation exhaustivity supplies the exact direct
or swapped pair; the incoming and outgoing coordinates use one reader. -/
theorem toy_top_velocity_distance_ge_neg_coefficient
    {d : ℕ} (presentation : M.Definition73AtomBranchPresentation atom)
    (hC : M.atomKind atom = .C) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (hunit : ‖definition73ContactNormal epsilon
      (reader.2 atom, presentation.incomingPhasePair reader.1)‖ = 1)
    (hserial : presentation.outgoingPhasePair reader.1 =
      definition73SerialOutput (M.atomKind atom) epsilon
        (reader.2 atom, presentation.incomingPhasePair reader.1))
    {p q : M.Port} (hp : p ∈ M.topPortsAt atom) (hq : q ∈ M.topPortsAt atom)
    (hpq : M.portEdge p ≠ M.portEdge q) :
    -HardSphere.collisionCoefficient
        (presentation.incomingPhasePair reader.1).1.2
        (presentation.incomingPhasePair reader.1).2.2
        (definition73ContactNormal epsilon
          (reader.2 atom, presentation.incomingPhasePair reader.1)) ≤
      dist (reader.1 (M.portEdge p)).2 (reader.1 (M.portEdge q)).2 := by
  have hpair :
      -HardSphere.collisionCoefficient
          (presentation.incomingPhasePair reader.1).1.2
          (presentation.incomingPhasePair reader.1).2.2
          (definition73ContactNormal epsilon
            (reader.2 atom, presentation.incomingPhasePair reader.1)) ≤
        dist (presentation.outgoingPhasePair reader.1).1.2
          (presentation.outgoingPhasePair reader.1).2.2 := by
    rw [hserial, hC]
    exact toy_definition73SerialOutput_velocity_distance_ge_neg_coefficient
      epsilon _ hunit
  change _ ≤ dist (reader.1 (M.portEdge presentation.topFirst)).2
    (reader.1 (M.portEdge presentation.topSecond)).2 at hpair
  rcases presentation.top_exhaustive p hp with rfl | rfl <;>
    rcases presentation.top_exhaustive q hq with rfl | rfl
  · exact False.elim (hpq rfl)
  · exact hpair
  · simpa only [dist_comm] using hpair
  · exact False.elim (hpq rfl)

end RawIncidence.Definition73AtomBranchPresentation

namespace RawIncidence

/-- Actual C serial equations and quantitative incoming coefficient bounds
over a supplied support imply all-`{33}` goodness, together with the original
time gaps. The lower bound is a separate explicit hypothesis at every atom. -/
theorem toy_allThirtyThreeGood_of_collision_coefficient (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (presentations : ∀ atom : M.Atom, M.Definition73AtomBranchPresentation atom)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hsupport : support.Nonempty)
    (htime : ∀ m n : M.Atom, m ≠ n → ∀ reader ∈ support,
      initialLinkFarFactor d epsilon ≤ |reader.2 m - reader.2 n|)
    (hunit : ∀ atom : M.Atom, ∀ reader ∈ support,
      ‖definition73ContactNormal epsilon
        (reader.2 atom, (presentations atom).incomingPhasePair reader.1)‖ = 1)
    (hserial : ∀ atom : M.Atom, ∀ reader ∈ support,
      (presentations atom).outgoingPhasePair reader.1 =
        definition73SerialOutput (M.atomKind atom) epsilon
          (reader.2 atom, (presentations atom).incomingPhasePair reader.1))
    (hcoefficient : ∀ atom : M.Atom, ∀ reader ∈ support,
      initialLinkFarFactor d epsilon ≤
        -HardSphere.collisionCoefficient
          ((presentations atom).incomingPhasePair reader.1).1.2
          ((presentations atom).incomingPhasePair reader.1).2.2
          (definition73ContactNormal epsilon
            (reader.2 atom, (presentations atom).incomingPhasePair reader.1))) :
    support.Nonempty ∧ M.ToyAllThirtyThreeGood layers d epsilon support := by
  apply M.toy_allThirtyThreeGood_of_top_velocity_separation
    hpath hC hacyclic htop hbottom layers d epsilon support hsupport htime
  intro atom p hp q hq hpq reader hreader
  exact (hcoefficient atom reader hreader).trans
    ((presentations atom).toy_top_velocity_distance_ge_neg_coefficient
      (hC atom) epsilon reader (hunit atom reader hreader)
      (hserial atom reader hreader) hp hq hpq)

end RawIncidence
end
end Boltzmann.Molecule
