module

public import Boltzmann.Molecule.Section14ReferenceNearFar
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Retain the actual recorded pair for the far reference branch

The two free references identify the fixed original segments of the SAME
recorded 33A pair. Retaining that pair supplies the actual far-case native
gain and its count in Section 14, rather than only an aggregate good count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- The SAME recorded first pair and its literal fixed/reference segments.
The record is independent of the analytic support and near/far subcase. -/
structure Section14FirstPairWitness (M : RawIncidence)
    (steps : List (Finset M.Atom × Finset M.Atom)) (first second : M.Port) where
  before : List (Finset M.Atom × Finset M.Atom)
  remaining : Finset M.Atom
  firstAtom : M.Atom
  secondAtom : M.Atom
  after : List (Finset M.Atom × Finset M.Atom)
  record : steps = before ++ (remaining, {firstAtom, secondAtom}) :: after
  different : firstAtom ≠ secondAtom
  shape : M.PieceIsThirtyThreeA remaining {firstAtom, secondAtom}
  firstFixed : M.Port
  secondFixed : M.Port
  firstOwner : M.portAtom firstFixed = firstAtom
  secondOwner : M.portAtom secondFixed = secondAtom
  firstForm : M.portForm remaining firstFixed = .nonemptyEnd .fixed
  secondForm : M.portForm remaining secondFixed = .nonemptyEnd .fixed
  firstSegment : M.SameMaximalOvSegment (M.portEdge firstFixed) (M.portEdge first)
  secondSegment : M.SameMaximalOvSegment (M.portEdge secondFixed) (M.portEdge second)

/-- Original contact and the literal far reference branch make this SAME
recorded pair good in Definition 9.4, with no target goodness assumption. -/
theorem section14_first_pair_far_good
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular)
    {steps : List (Finset M.Atom × Finset M.Atom)} {first second : M.Port}
    (pair : Section14FirstPairWitness M steps first second)
    {d : ℕ} (epsilon : ℝ) (original : M.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d M))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (original atom).definition73RegularContactStateSet epsilon)
    (far : ∀ state ∈ support,
      state ∈ nearFarCases d M epsilon (M.portEdge first) (M.portEdge second) 1)
    (links : InitialLinkData M) (layers : LayerData M) :
    (GoodnessContext.mk epsilon support links layers).IsGoodThirtyThreeA
      ((CutComponent.remainderOf M pair.remaining).piece {pair.firstAtom, pair.secondAtom}) := by
  have kept (port : M.Port) (member : M.portAtom port ∈ ({pair.firstAtom, pair.secondAtom} : Finset M.Atom))
      (fixed : M.portForm pair.remaining port = .nonemptyEnd .fixed) :
      ((CutComponent.remainderOf M pair.remaining).piece {pair.firstAtom, pair.secondAtom}).IsFixedPort port := by
    refine ⟨member, ?_⟩
    rw [CutComponent.piece_remainderOf_portForm M path acyclic regular _ _ member]
    have fixedPiece : port ∈ M.fixedPiecePortsAt pair.remaining {pair.firstAtom, pair.secondAtom} (M.portAtom port) := by
      rw [M.fixedPiecePortsAt_eq path regular member]
      exact (M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, fixed⟩
    exact ((M.mem_fixedPiecePortsAt _ _ _ _).mp fixedPiece).2
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular _ _).mpr pair.shape,
    pair.firstAtom, pair.secondAtom, pair.different, rfl, pair.firstFixed, pair.secondFixed,
    kept _ (by rw [pair.firstOwner]; simp) pair.firstForm, pair.firstOwner,
    kept _ (by rw [pair.secondOwner]; simp) pair.secondForm, pair.secondOwner, Or.inl ?_⟩
  intro state member
  have firstPhase := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    original epsilon state (contacts state member) pair.firstSegment
  have secondPhase := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    original epsilon state (contacts state member) pair.secondSegment
  have apart := far state member
  change nearThreshold d epsilon < dist (state.1 (M.portEdge first)).1
    (state.1 (M.portEdge second)).1 at apart
  change nearThreshold d epsilon ≤ dist (state.1 (M.portEdge pair.firstFixed)).1
    (state.1 (M.portEdge pair.secondFixed)).1
  rw [firstPhase, secondPhase]
  exact le_of_lt apart

end
end Boltzmann.Molecule.RawIncidence
