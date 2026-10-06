module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Pointwise nondegeneracy supplies the original serial support gaps


Locked source: arXiv:2408.07818v3, Proposition 9.3(2), equation (9.23),
and Definition 9.4 on printed pages 78 and 83--84.  The pointwise predicates
already formalized from Definition 12.16 use exactly `RawIncidence.upsilon d`.
Negating the atom predicate at both exhaustive C-atoms excludes every pair
of distinct incident edges, not merely one selected pair.  A genuine parent
bond supplies the ov-adjacency required by the clock-pair predicate.

The second theorem only restricts the SAME original test by a cell indicator.
Its pointwise cell invariant and its scale/velocity/signed-time reader
equalities are explicit premises.  This file does not establish that a
splitting algorithm selects such cells, replace the invariant by legacy
existential goodness, or negate a support-wide existential quantifier.
There is no arbitrary-exponent, measure, source-density, or profile claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PointwiseNondegenerateSerialSupport

noncomputable section

/-- The actual pointwise predicates imply the clock gap and ALL incident-edge
velocity gaps at the paper's fixed exponent.  Fixed ends are not discarded. -/
theorem clock_and_incident_velocity_gaps
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (kindF : M.atomKind F = .C) (kindG : M.atomKind G = .C)
    (bond : M.Edge) (parent : M.ParentVia bond F G)
    (nondegenerateF : ¬ M.definition1216WeaklyDegenerateAtom D F)
    (nondegenerateG : ¬ M.definition1216WeaklyDegenerateAtom D G)
    (nondegeneratePair : ¬ M.definition1216WeaklyDegeneratePair D F G) :
    D.eps ^ RawIncidence.upsilon d ≤ |D.t F - D.t G| ∧
      ∀ (atom : M.Atom) (edge edge' : M.Edge), edge ≠ edge' →
        (∃ side, M.EdgeAtAtomOnSide atom side edge) →
        (∃ side, M.EdgeAtAtomOnSide atom side edge') →
        D.eps ^ RawIncidence.upsilon d ≤ ‖D.v edge - D.v edge'‖ := by
  have adjacent : M.OvAdjacent F G :=
    M.ovAdjacent_of_ovParent (M.ovParent_of_parentVia parent)
  have clockStrict : D.epsUpsilon < |D.t F - D.t G| := by
    apply lt_of_not_ge
    intro near
    exact nondegeneratePair ⟨different, adjacent, kindF, kindG, near⟩
  refine ⟨?_, ?_⟩
  · simpa only [RawIncidence.SplittingData.epsUpsilon] using clockStrict.le
  · intro atom edge edge' differentEdges incident incident'
    have kind : M.atomKind atom = .C := by
      rcases exhaustive atom with rfl | rfl
      · exact kindF
      · exact kindG
    have nondegenerate : ¬ M.definition1216WeaklyDegenerateAtom D atom := by
      rcases exhaustive atom with rfl | rfl
      · exact nondegenerateF
      · exact nondegenerateG
    obtain ⟨side, atEdge⟩ := incident
    obtain ⟨side', atEdge'⟩ := incident'
    have velocityStrict : D.epsUpsilon < dist (D.v edge) (D.v edge') := by
      apply lt_of_not_ge
      intro near
      exact nondegenerate ⟨edge, edge', kind,
        M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge,
        M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge', differentEdges, near⟩
    simpa only [RawIncidence.SplittingData.epsUpsilon, dist_eq_norm] using
      velocityStrict.le

/-- A pointwise nondegenerate cell supplies exactly the lower-gap clauses for
its original signed test, while inheriting the original strict domain (7.5)
and speed cap.  No state, fixed phase, clock sign, or test is replaced. -/
theorem indicator_support_of_pointwise_nondegenerate
    {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (kindF : M.atomKind F = .C) (kindG : M.atomKind G = .C)
    (bond : M.Edge) (parent : M.ParentVia bond F G)
    (epsilon R : ℝ) (layers : LayerData M) (tau : PositiveLayerWidth)
    (cell : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (data : Definition73AllEdgeRealAssociatedVariables d M → M.SplittingData d)
    (sameScale : ∀ state ∈ cell, (data state).eps = epsilon)
    (sameVelocity : ∀ state ∈ cell, ∀ edge : M.Edge,
      (data state).v edge = (state.1 edge).2)
    (sameSignedTime : ∀ state ∈ cell, ∀ atom : M.Atom,
      (data state).t atom = state.2 atom)
    (cellNondegenerate : ∀ state ∈ cell,
      ¬ M.definition1216WeaklyDegenerateAtom (data state) F ∧
      ¬ M.definition1216WeaklyDegenerateAtom (data state) G ∧
      ¬ M.definition1216WeaklyDegeneratePair (data state) F G)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        ∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ R) :
    ∀ state, cell.indicator Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ R) ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
      (∀ (atom : M.Atom) (edge edge' : M.Edge), edge ≠ edge' →
        (∃ side, M.EdgeAtAtomOnSide atom side edge) →
        (∃ side, M.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤
          ‖(state.1 edge).2 - (state.1 edge').2‖) := by
  classical
  intro state nonzero
  have member : state ∈ cell := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside Q)
  have originalNonzero : Q state ≠ 0 := by
    simpa only [Set.indicator_of_mem member] using nonzero
  obtain ⟨inDomain, speedCap⟩ := support state originalNonzero
  obtain ⟨notF, notG, notPair⟩ := cellNondegenerate state member
  obtain ⟨clockGap, velocityGaps⟩ := clock_and_incident_velocity_gaps
    (data state) F G different exhaustive kindF kindG bond parent notF notG notPair
  refine ⟨inDomain, speedCap, ?_, ?_⟩
  · simpa only [sameScale state member, sameSignedTime state member F,
      sameSignedTime state member G] using clockGap
  · intro atom edge edge' differentEdges incident incident'
    simpa only [sameScale state member, sameVelocity state member edge,
      sameVelocity state member edge'] using
      velocityGaps atom edge edge' differentEdges incident incident'

end

end Boltzmann.Molecule.PointwiseNondegenerateSerialSupport
