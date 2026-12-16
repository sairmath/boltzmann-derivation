module

public import Boltzmann.Molecule.Definition73ScheduledPrefixAgreement
public import Boltzmann.Molecule.Definition73RegularContactSupport
public import Boltzmann.Molecule.Definition73RegularContactKernel

/-!
# Causality of regular-contact states

Locked arXiv:2408.07818v3, Definition 7.3 (printed p. 64).

In the all-edge associated variables of Definition 7.3 an atom reads its two
incoming phases at its two bottom ports and carries its own time and its two
outgoing phases at its two top ports. The literal regular-contact equations
`definition73RegularContactStateSet` (strict incoming branch, radius
`epsilon`, original C/O serial output) determine the time and the outgoing
pair from the incoming pair. This file proves the resulting causality.

* `regular_time_outgoing_eq_of_incoming`: two states regular at one atom with
  the same incoming pair there have the same time and the same outgoing pair
  there. Uniqueness of the time is read from the existing local identity
  `definition73RegularContactKernel_eq_dirac`: at the common incoming pair the
  regular-contact kernel is the Dirac mass at `(t, serial output at t)` for
  EVERY strict incoming contact time `t`, and Dirac masses are injective.
* `regular_agree_of_downClosed`: let `D` be a set of atoms closed under the
  literal child relation (an atom one of whose displayed top slots is the
  edge of a bottom port of an atom of `D` lies in `D`). Two states that are
  regular at EVERY atom and agree on every bottom end read by a bottom port of
  an atom of `D` agree, at every atom of `D`, on the incoming pair, the
  outgoing pair and the time. The proof is strong induction along an
  arbitrary supplied atom linearization, through
  `bottomPort_isBottomEnd_or_topSlot_before`: every input edge of an atom is
  a bottom end or a top slot of a strictly earlier atom.
* `portEdge_phase_eq_of_downClosed`: consequently every edge at a bottom or a
  top port of an atom of `D` has the same phase in both states (the two
  displayed ports of each side exhaust the literal ports).
* `CausalChild` and `causalDownClosure`: the literal child relation and the
  down-closure `{x | x = root ∨ TransGen CausalChild x root}` of one atom;
  `causalDownClosure_closed` proves that it is closed, and
  `regular_agree_at_of_causalDownClosure` applies the main theorem at `root`.

## Nonclaims

The two states are arbitrary points: no measure, kernel composition or
almost-everywhere statement is made. Regularity at every atom is a
hypothesis; no existence of a regular state, no chronological order of the
atom times, and nothing about atoms outside `D` or about states that are not
regular (grazing, no contact) is claimed. The atom linearization is an
explicit argument (one exists under `ParentAcyclic`); no acyclicity is
derived from `LinePathWellFormed`, and the conclusions do not depend on the
chosen linearization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open MeasureTheory

variable {M : RawIncidence} {d : ℕ}

/-! ## One atom -/

/-- At one atom, the regular-contact equations determine the atom time and
the outgoing pair from the incoming pair: both states lie on the unique
strict incoming contact of the common incoming pair. -/
theorem regular_time_outgoing_eq_of_incoming {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    {first second : Definition73AllEdgeRealAssociatedVariables d M}
    (firstRegular : first ∈ presentation.definition73RegularContactStateSet epsilon)
    (secondRegular : second ∈ presentation.definition73RegularContactStateSet epsilon)
    (incoming : presentation.incomingPhasePair first.1 =
      presentation.incomingPhasePair second.1) :
    first.2 atom = second.2 atom ∧
      presentation.outgoingPhasePair first.1 = presentation.outgoingPhasePair second.1 := by
  obtain ⟨firstTime, firstRadius, firstOutput⟩ := firstRegular
  obtain ⟨secondTime, secondRadius, secondOutput⟩ := secondRegular
  rw [incoming] at firstTime firstRadius firstOutput
  have hpoint := dirac_eq_dirac_iff.mp
    ((definition73RegularContactKernel_eq_dirac (M.atomKind atom)
        (presentation.incomingPhasePair second.1) firstTime firstRadius).symm.trans
      (definition73RegularContactKernel_eq_dirac (M.atomKind atom)
        (presentation.incomingPhasePair second.1) secondTime secondRadius))
  have htime : first.2 atom = second.2 atom := congrArg Prod.fst hpoint
  refine ⟨htime, ?_⟩
  rw [firstOutput, secondOutput, htime]

/-- Equal outgoing pairs give equal phases on both displayed top slots. -/
theorem topEdgeAtSlot_phase_eq_of_outgoing {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    {first second : Definition73AllEdgePhaseConfiguration d M}
    (outgoing : presentation.outgoingPhasePair first = presentation.outgoingPhasePair second)
    (slot : Fin 2) :
    first (presentation.topEdgeAtSlot slot) = second (presentation.topEdgeAtSlot slot) := by
  simp only [RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot,
    RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot]
  split_ifs
  · exact congrArg Prod.fst outgoing
  · exact congrArg Prod.snd outgoing

/-! ## Down-closed sets of atoms -/

/-- Causality of regular-contact states. Let `D` be closed under the literal
child relation. Two states that are regular at every atom and agree on the
bottom ends read by the atoms of `D` agree, at every atom of `D`, on the
incoming pair, the outgoing pair and the time. Strong induction along the
supplied linearization: every input edge of an atom is a bottom end or a top
slot of a strictly earlier child, which lies in `D`. -/
theorem regular_agree_of_downClosed
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (D : Set M.Atom)
    (closed : ∀ atom ∈ D, ∀ (child : M.Atom) (slot : Fin 2) (port : M.Port),
      port ∈ M.bottomPortsAt atom →
        (presentations child).topEdgeAtSlot slot = M.portEdge port → child ∈ D)
    (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (firstRegular : ∀ atom,
      first ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (secondRegular : ∀ atom,
      second ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (bottoms : ∀ atom ∈ D, ∀ port ∈ M.bottomPortsAt atom,
      M.IsBottomEnd (M.portEdge port) →
        first.1 (M.portEdge port) = second.1 (M.portEdge port)) :
    ∀ atom ∈ D,
      (presentations atom).incomingPhasePair first.1 =
          (presentations atom).incomingPhasePair second.1 ∧
        (presentations atom).outgoingPhasePair first.1 =
          (presentations atom).outgoingPhasePair second.1 ∧
        first.2 atom = second.2 atom := by
  have key : ∀ n : ℕ, ∀ atom ∈ D, (schedule.indexOf atom).val = n →
      (presentations atom).incomingPhasePair first.1 =
          (presentations atom).incomingPhasePair second.1 ∧
        (presentations atom).outgoingPhasePair first.1 =
          (presentations atom).outgoingPhasePair second.1 ∧
        first.2 atom = second.2 atom := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih atom hatom hindex
    have hread : ∀ port ∈ M.bottomPortsAt atom,
        first.1 (M.portEdge port) = second.1 (M.portEdge port) := by
      intro port hport
      have hport' : port ∈ M.bottomPortsAt (schedule.atomAt (schedule.indexOf atom)) := by
        rwa [schedule.atomAt_indexOf]
      rcases schedule.bottomPort_isBottomEnd_or_topSlot_before hpath presentations
          (schedule.indexOf atom) hport' with hboundary | ⟨child, slot, hbefore, hshared⟩
      · exact bottoms atom hatom port hport hboundary
      · have hchild : child ∈ D := closed atom hatom child slot port hport hshared
        have hagree := ih (schedule.indexOf child).val (lt_of_lt_of_eq hbefore hindex)
          child hchild rfl
        rw [← hshared]
        exact topEdgeAtSlot_phase_eq_of_outgoing (presentations child) hagree.2.1 slot
    have hincoming : (presentations atom).incomingPhasePair first.1 =
        (presentations atom).incomingPhasePair second.1 :=
      Prod.ext (hread _ (presentations atom).bottomFirst_mem)
        (hread _ (presentations atom).bottomSecond_mem)
    obtain ⟨htime, houtgoing⟩ := regular_time_outgoing_eq_of_incoming (presentations atom)
      epsilon (firstRegular atom) (secondRegular atom) hincoming
    exact ⟨hincoming, houtgoing, htime⟩
  intro atom hatom
  exact key _ atom hatom rfl

/-- Every edge at a bottom or a top port of an atom of a down-closed set has
the same phase in two regular states agreeing on the bottom ends read by
that set. The displayed presentation ports exhaust the literal ports. -/
theorem portEdge_phase_eq_of_downClosed
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (D : Set M.Atom)
    (closed : ∀ atom ∈ D, ∀ (child : M.Atom) (slot : Fin 2) (port : M.Port),
      port ∈ M.bottomPortsAt atom →
        (presentations child).topEdgeAtSlot slot = M.portEdge port → child ∈ D)
    (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (firstRegular : ∀ atom,
      first ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (secondRegular : ∀ atom,
      second ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (bottoms : ∀ atom ∈ D, ∀ port ∈ M.bottomPortsAt atom,
      M.IsBottomEnd (M.portEdge port) →
        first.1 (M.portEdge port) = second.1 (M.portEdge port)) :
    ∀ atom ∈ D, ∀ port : M.Port,
      port ∈ M.bottomPortsAt atom ∨ port ∈ M.topPortsAt atom →
        first.1 (M.portEdge port) = second.1 (M.portEdge port) := by
  intro atom hatom port hport
  obtain ⟨hincoming, houtgoing, -⟩ := regular_agree_of_downClosed schedule hpath
    presentations epsilon D closed first second firstRegular secondRegular bottoms atom hatom
  rcases hport with hbottom | htop
  · rcases (presentations atom).bottom_exhaustive port hbottom with rfl | rfl
    · exact congrArg Prod.fst hincoming
    · exact congrArg Prod.snd hincoming
  · rcases (presentations atom).top_exhaustive port htop with rfl | rfl
    · exact congrArg Prod.fst houtgoing
    · exact congrArg Prod.snd houtgoing

/-! ## The down-closure of one atom -/

/-- The literal child relation: one of `child`'s displayed top slots is the
edge of a bottom port of `parent`. -/
def CausalChild (presentations : M.Definition73AtomBranchPresentationFamily)
    (child parent : M.Atom) : Prop :=
  ∃ (slot : Fin 2) (port : M.Port), port ∈ M.bottomPortsAt parent ∧
    (presentations child).topEdgeAtSlot slot = M.portEdge port

/-- The down-closure of one atom: the atom and all its iterated literal
children. -/
def causalDownClosure (presentations : M.Definition73AtomBranchPresentationFamily)
    (root : M.Atom) : Set M.Atom :=
  {x | x = root ∨ Relation.TransGen (CausalChild presentations) x root}

theorem mem_causalDownClosure_self
    (presentations : M.Definition73AtomBranchPresentationFamily) (root : M.Atom) :
    root ∈ causalDownClosure presentations root :=
  Or.inl rfl

/-- The down-closure of one atom is closed under the literal child relation,
in the exact form of the closedness hypothesis of
`regular_agree_of_downClosed`. -/
theorem causalDownClosure_closed
    (presentations : M.Definition73AtomBranchPresentationFamily) (root : M.Atom) :
    ∀ atom ∈ causalDownClosure presentations root,
      ∀ (child : M.Atom) (slot : Fin 2) (port : M.Port),
        port ∈ M.bottomPortsAt atom →
          (presentations child).topEdgeAtSlot slot = M.portEdge port →
            child ∈ causalDownClosure presentations root := by
  intro atom hatom child slot port hport hshared
  have hstep : CausalChild presentations child atom := ⟨slot, port, hport, hshared⟩
  refine Or.inr ?_
  rcases hatom with hroot | htrans
  · rw [← hroot]
    exact Relation.TransGen.single hstep
  · exact Relation.TransGen.head hstep htrans

/-- Causality at one atom: two states regular at every atom and agreeing on
the bottom ends read by the down-closure of `root` agree at `root` on the
incoming pair, the outgoing pair and the time. -/
theorem regular_agree_at_of_causalDownClosure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (root : M.Atom) (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (firstRegular : ∀ atom,
      first ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (secondRegular : ∀ atom,
      second ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (bottoms : ∀ atom ∈ causalDownClosure presentations root, ∀ port ∈ M.bottomPortsAt atom,
      M.IsBottomEnd (M.portEdge port) →
        first.1 (M.portEdge port) = second.1 (M.portEdge port)) :
    (presentations root).incomingPhasePair first.1 =
        (presentations root).incomingPhasePair second.1 ∧
      (presentations root).outgoingPhasePair first.1 =
        (presentations root).outgoingPhasePair second.1 ∧
      first.2 root = second.2 root :=
  regular_agree_of_downClosed schedule hpath presentations epsilon
    (causalDownClosure presentations root) (causalDownClosure_closed presentations root)
    first second firstRegular secondRegular bottoms root
    (mem_causalDownClosure_self presentations root)

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
