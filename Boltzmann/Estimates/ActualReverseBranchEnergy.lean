module

public import Boltzmann.Molecule.ActualClockOrientationReversal
public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Molecule.Cutting.ToyCollisionMomentum
public import Boltzmann.Estimates.ActualDescendantVelocityProduct

/-!
# Original branch energy under literal orientation reversal

Locked arXiv:2408.07818v3, printed90--92, equations(9.83),(9.90)
and the upside-down-tree discussion. The existing raw-incidence reversal
keeps every atom, port, edge, owner and fixed/free status. The presentation
below swaps only the two sides, keeping slot zero and slot one unchanged;
the serial line-owner equalities are reversed by symmetry.

Energy alone does not identify incoming and outgoing relative speeds.
The conditional algebraic lemma uses BOTH conserved momentum and energy.
The actual regular-contact instantiation proves momentum from the actual
serial output and obtains energy from ActualRegularLocalEnergy. It adds
no diameter positivity, dimension, source-finiteness or ambient-AE premise.

The reversed descendant estimate then bounds the ORIGINAL incoming
velocity product with actual ancestor counts and incident ORIGINAL TOP
energy, on the SAME original edge velocity map. Isolated empty top ends
are not charged to atoms. This is a pointwise regular-contact result,
not a reversed regular-source law, a constant raw-bottom statement, a
forest decomposition, or the complete Proposition9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualReverseBranchEnergy

open Classical
open ActualClockOrientationReversal
open scoped BigOperators

noncomputable section

private theorem reverse_bottom_mem (M : RawIncidence) (atom : M.Atom) (port : M.Port) :
    port ∈ M.toyReverse.bottomPortsAt atom ↔ port ∈ M.topPortsAt atom := by
  rw [M.toyReverse.mem_bottomPortsAt, M.mem_topPortsAt]
  change (M.portAtom port = atom ∧ (M.portSide port).toyReverse = .bottom) ↔
    M.portAtom port = atom ∧ M.portSide port = .top
  rw [Side.toyReverse_eq_bottom]

private theorem reverse_top_mem (M : RawIncidence) (atom : M.Atom) (port : M.Port) :
    port ∈ M.toyReverse.topPortsAt atom ↔ port ∈ M.bottomPortsAt atom := by
  rw [M.toyReverse.mem_topPortsAt, M.mem_bottomPortsAt]
  change (M.portAtom port = atom ∧ (M.portSide port).toyReverse = .top) ↔
    M.portAtom port = atom ∧ M.portSide port = .bottom
  rw [Side.toyReverse_eq_top]

/-- Reverse the two sides of the genuine branch presentation without
exchanging its slots or changing any raw port or edge identity. -/
def reversePresentation {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.toyReverse.Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.topFirst
  bottomSecond := presentation.topSecond
  topFirst := presentation.bottomFirst
  topSecond := presentation.bottomSecond
  bottomFirst_mem := (reverse_bottom_mem M atom _).mpr presentation.topFirst_mem
  bottomSecond_mem := (reverse_bottom_mem M atom _).mpr presentation.topSecond_mem
  topFirst_mem := (reverse_top_mem M atom _).mpr presentation.bottomFirst_mem
  topSecond_mem := (reverse_top_mem M atom _).mpr presentation.bottomSecond_mem
  bottomFirst_ne_second := presentation.topFirst_ne_second
  topFirst_ne_second := presentation.bottomFirst_ne_second
  first_serial := ⟨(reverse_bottom_mem M atom _).mpr presentation.topFirst_mem,
    (reverse_top_mem M atom _).mpr presentation.bottomFirst_mem,
    presentation.first_serial.2.2.symm⟩
  second_serial := ⟨(reverse_bottom_mem M atom _).mpr presentation.topSecond_mem,
    (reverse_top_mem M atom _).mpr presentation.bottomSecond_mem,
    presentation.second_serial.2.2.symm⟩
  bottom_exhaustive port member :=
    presentation.top_exhaustive port ((reverse_bottom_mem M atom port).mp member)
  top_exhaustive port member :=
    presentation.bottom_exhaustive port ((reverse_top_mem M atom port).mp member)

/-- Reversed incoming slot i is the original outgoing slot i. -/
theorem reversePresentation_bottomEdgeAtSlot {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (slot : Fin 2) :
    (reversePresentation presentation).bottomEdgeAtSlot slot =
      presentation.topEdgeAtSlot slot := by
  rfl

/-- Reversed outgoing slot i is the original incoming slot i. -/
theorem reversePresentation_topEdgeAtSlot {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (slot : Fin 2) :
    (reversePresentation presentation).topEdgeAtSlot slot =
      presentation.bottomEdgeAtSlot slot := by
  rfl

/-- Conserved vector momentum and scalar energy imply equality of relative
speed. Neither conservation hypothesis is replaced by the other. -/
theorem relative_speed_eq_of_conservation {d : ℕ}
    (first second firstOut secondOut : Velocity d)
    (momentum : first + second = firstOut + secondOut)
    (energy : ‖first‖ ^ 2 + ‖second‖ ^ 2 = ‖firstOut‖ ^ 2 + ‖secondOut‖ ^ 2) :
    ‖first - second‖ = ‖firstOut - secondOut‖ := by
  have incoming := parallelogram_law_with_norm ℝ first second
  have outgoing := parallelogram_law_with_norm ℝ firstOut secondOut
  rw [momentum, energy] at incoming
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

private theorem local_momentum_eq_of_regularContact
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : state ∈ presentation.definition73RegularContactStateSet epsilon) :
    (state.1 (presentation.bottomEdgeAtSlot 0)).2 +
        (state.1 (presentation.bottomEdgeAtSlot 1)).2 =
      (state.1 (presentation.topEdgeAtSlot 0)).2 +
        (state.1 (presentation.topEdgeAtSlot 1)).2 := by
  change (presentation.incomingPhasePair state.1).1.2 +
      (presentation.incomingPhasePair state.1).2.2 =
    (presentation.outgoingPhasePair state.1).1.2 +
      (presentation.outgoingPhasePair state.1).2.2
  rw [regular.2.2]
  exact (toy_definition73SerialOutput_momentum (M.atomKind atom) epsilon
    (state.2 atom, presentation.incomingPhasePair state.1)).symm

/-- The original incoming/outgoing relative speeds agree at actual regular
contact, for either C or O and every real diameter. -/
theorem local_relative_speed_eq_of_regularContact
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : state ∈ presentation.definition73RegularContactStateSet epsilon) :
    ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
        (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ =
      ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
        (state.1 (presentation.topEdgeAtSlot 1)).2‖ := by
  exact relative_speed_eq_of_conservation _ _ _ _
    (local_momentum_eq_of_regularContact presentation epsilon state regular)
    (ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      presentation epsilon state regular)

/-- The upside-down-tree velocity estimate on the SAME original velocity
map. Its algebraic hypotheses are explicit and independent of a source law. -/
theorem incoming_product_le_incident_ancestor_product_exp_of_conservation
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localMomentum : ∀ atom : M.Atom,
      velocity ((presentations atom).bottomEdgeAtSlot 0) +
          velocity ((presentations atom).bottomEdgeAtSlot 1) =
        velocity ((presentations atom).topEdgeAtSlot 0) +
          velocity ((presentations atom).topEdgeAtSlot 1))
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ M.atomCount *
        Real.exp ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
          ∑ edge ∈ M.topEndEdges.filter (fun edge =>
            ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .top edge),
            ‖velocity edge‖ ^ (4 / 3 : ℝ)) := by
  classical
  let reversed : M.toyReverse.Definition73AtomBranchPresentationFamily :=
    fun atom => reversePresentation (presentations atom)
  have reversedEnergy : ∀ atom : M.toyReverse.Atom,
      ‖velocity ((reversed atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((reversed atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((reversed atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((reversed atom).topEdgeAtSlot 1)‖ ^ 2 := by
    intro atom
    change ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 =
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2
    exact (localEnergy atom).symm
  have estimate := ActualDescendantVelocityProduct.velocity_product_le_incident_descendant_product_exp
    M.toyReverse (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic acyclic)
    (oneParent_toyReverse_of_oneChild M oneChild) reversed velocity reversedEnergy
  have productEqual :
      (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) =
      ∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
        velocity ((presentations atom).topEdgeAtSlot 1)‖) := by
    apply Finset.prod_congr rfl
    intro atom _
    rw [relative_speed_eq_of_conservation _ _ _ _ (localMomentum atom) (localEnergy atom)]
  rw [productEqual]
  change (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
    velocity ((presentations atom).topEdgeAtSlot 1)‖)) ≤ _ at estimate
  simpa only [
    descendantsOf_toyReverse_eq_ancestorsOf, RawIncidence.toyReverse_bottomEndEdges,
    RawIncidence.toyReverse_edgeAtAtomOnSide, Side.toyReverse] using estimate

/-- Actual regular-contact instantiation: all local conservation facts are
derived, while every atom/edge velocity remains in the original state. -/
theorem incoming_product_le_incident_ancestor_product_exp_of_regularContact
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    (∏ atom : M.Atom, (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
      (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
      (∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ M.atomCount *
        Real.exp ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
          ∑ edge ∈ M.topEndEdges.filter (fun edge =>
            ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .top edge),
            ‖(state.1 edge).2‖ ^ (4 / 3 : ℝ)) := by
  exact incoming_product_le_incident_ancestor_product_exp_of_conservation
    M hpath acyclic oneChild presentations (fun edge => (state.1 edge).2)
    (fun atom => local_momentum_eq_of_regularContact
      (presentations atom) epsilon state (regular atom))
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (regular atom))

end

end Boltzmann.Molecule.ActualReverseBranchEnergy
