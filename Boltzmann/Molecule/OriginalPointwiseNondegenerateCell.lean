module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment

/-!
# The literal original pointwise nondegenerate event


Locked Definition8.9, printed70, Definition9.4, printed83--84, and the
pointwise predicates of Definition12.16, printed150. The event uses the
canonical RawIncidence.upsilon d and strict gaps, exactly complementary
to the weak predicates' non-strict inequalities. Every distinct incident
edge pair is retained, including original fixed ends and bond edges.

Openness and Borel measurability follow from finite original coordinates.
For an EXISTING SplittingData with explicitly matching scale, velocities
and signed clocks, membership is equivalent to the three actual pointwise
nonweak predicates at two exhaustive C-atoms joined by a genuine parent
bond. No initial links, cut order or other history are constructed or
changed. This is one event/representation bridge, not an algorithmic
selection, support-wide goodness, null-frontier or profile theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalPointwiseNondegenerateCell

noncomputable section

/-- Strict clock separation and ALL strict distinct incident-edge velocity
gaps on the original all-edge/signed-time carrier. -/
def cell {M : RawIncidence} {d : ℕ} (F G : M.Atom) (epsilon : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | epsilon ^ RawIncidence.upsilon d < |state.2 F - state.2 G| ∧
    ∀ (atom : M.Atom) (edge edge' : M.Edge), edge ≠ edge' →
      (∃ side, M.EdgeAtAtomOnSide atom side edge) →
      (∃ side, M.EdgeAtAtomOnSide atom side edge') →
      epsilon ^ RawIncidence.upsilon d < ‖(state.1 edge).2 - (state.1 edge').2‖}

/-- Only finitely many original coordinate inequalities occur. -/
theorem isOpen_cell {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) : IsOpen (cell (d := d) F G epsilon) := by
  unfold cell
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_lt continuous_const (by fun_prop)).inter ?_
  refine isOpen_iInter_of_finite fun atom =>
    isOpen_iInter_of_finite fun edge =>
    isOpen_iInter_of_finite fun edge' =>
    isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const (by fun_prop)

/-- The literal strict-gap event is Borel measurable without a source law. -/
theorem measurableSet_cell {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) : MeasurableSet (cell (d := d) F G epsilon) :=
  (isOpen_cell F G epsilon).measurableSet

/-- The event supplies exactly the pointwise cell invariant for existing
splitting data with matching ORIGINAL readers; no history is replaced. -/
theorem mem_cell_iff_pointwise_nondegenerate
    {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (kindF : M.atomKind F = .C) (kindG : M.atomKind G = .C)
    (bond : M.Edge) (parent : M.ParentVia bond F G)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (D : M.SplittingData d)
    (sameScale : D.eps = epsilon)
    (sameVelocity : ∀ edge : M.Edge, D.v edge = (state.1 edge).2)
    (sameSignedTime : ∀ atom : M.Atom, D.t atom = state.2 atom) :
    state ∈ cell F G epsilon ↔
      ¬ M.definition1216WeaklyDegenerateAtom D F ∧
      ¬ M.definition1216WeaklyDegenerateAtom D G ∧
      ¬ M.definition1216WeaklyDegeneratePair D F G := by
  have incident_of_mem {atom : M.Atom} {edge : M.Edge}
      (member : edge ∈ M.edgesAtAtom atom) :
      ∃ side, M.EdgeAtAtomOnSide atom side edge := by
    obtain ⟨port, atAtom, atEdge⟩ := (M.mem_edgesAtAtom atom edge).mp member
    exact ⟨M.portSide port, (M.edgeAtAtomOnSide_iff atom (M.portSide port) edge).mpr
      ⟨port, atAtom, rfl, atEdge⟩⟩
  constructor
  · intro member
    have notAtom (atom : M.Atom) : ¬ M.definition1216WeaklyDegenerateAtom D atom := by
      rintro ⟨edge, edge', _kind, atEdge, atEdge', differentEdges, near⟩
      have far := member.2 atom edge edge' differentEdges
        (incident_of_mem atEdge) (incident_of_mem atEdge')
      have strict : D.epsUpsilon < dist (D.v edge) (D.v edge') := by
        simpa only [RawIncidence.SplittingData.epsUpsilon, sameScale,
          sameVelocity edge, sameVelocity edge', dist_eq_norm] using far
      exact (not_lt_of_ge near) strict
    refine ⟨notAtom F, notAtom G, ?_⟩
    intro weak
    have strict : D.epsUpsilon < |D.t F - D.t G| := by
      simpa only [RawIncidence.SplittingData.epsUpsilon, sameScale,
        sameSignedTime F, sameSignedTime G] using member.1
    exact (not_lt_of_ge weak.2.2.2.2) strict
  · rintro ⟨notF, notG, notPair⟩
    have adjacent : M.OvAdjacent F G :=
      M.ovAdjacent_of_ovParent (M.ovParent_of_parentVia parent)
    have clockStrict : D.epsUpsilon < |D.t F - D.t G| := by
      apply lt_of_not_ge
      intro near
      exact notPair ⟨different, adjacent, kindF, kindG, near⟩
    refine ⟨?_, ?_⟩
    · simpa only [RawIncidence.SplittingData.epsUpsilon, sameScale,
        sameSignedTime F, sameSignedTime G] using clockStrict
    · intro atom edge edge' differentEdges incident incident'
      have kind : M.atomKind atom = .C := by
        rcases exhaustive atom with rfl | rfl
        · exact kindF
        · exact kindG
      have notAtom : ¬ M.definition1216WeaklyDegenerateAtom D atom := by
        rcases exhaustive atom with rfl | rfl
        · exact notF
        · exact notG
      obtain ⟨side, atEdge⟩ := incident
      obtain ⟨side', atEdge'⟩ := incident'
      have velocityStrict : D.epsUpsilon < dist (D.v edge) (D.v edge') := by
        apply lt_of_not_ge
        intro near
        exact notAtom ⟨edge, edge', kind,
          M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge,
          M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge', differentEdges, near⟩
      simpa only [RawIncidence.SplittingData.epsUpsilon, sameScale,
        sameVelocity edge, sameVelocity edge', dist_eq_norm] using velocityStrict

end

end Boltzmann.Molecule.OriginalPointwiseNondegenerateCell
