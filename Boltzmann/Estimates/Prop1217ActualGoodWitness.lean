module

public import Boltzmann.Estimates.Prop1217ActualGoodEventMeasurability
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod

/-!
# Literal finite witnesses for the original good-piece alternatives

Expose the finite atom, port and alternative choices already quantified
in Definition 9.4. A witness specifies one original alternative completely;
its validity retains the original physical data and actual prior-cut
history. Existence is equivalent to the original IsGoodPiece predicate.
This supplies genuine fixed witnesses for later support-wide splitting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A bounded tuple of literal original atom and port identities and
clause codes. Repeated entries fill the unused slots of shorter clauses. -/
structure q1217GoodWitness (M : RawIncidence) where
  kind : Fin 5
  branch : Fin 6
  first : M.Atom
  second : M.Atom
  third : M.Atom
  fixed : M.Port
  left : M.Port
  right : M.Port

private def witnessTuple {M : RawIncidence} (w : q1217GoodWitness M) :
    (Fin 5 × Fin 6) × (M.Atom × M.Atom × M.Atom) × (M.Port × M.Port × M.Port) :=
  ((w.kind, w.branch), (w.first, w.second, w.third), (w.fixed, w.left, w.right))

private theorem witnessTuple_injective (M : RawIncidence) :
    Function.Injective (witnessTuple (M := M)) := by
  intro first second same
  cases first
  cases second
  simp only [witnessTuple, Prod.mk.injEq] at same
  rcases same with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  rfl

noncomputable instance (M : RawIncidence) : Fintype (q1217GoodWitness M) :=
  Fintype.ofInjective witnessTuple (witnessTuple_injective M)

private def threeWitness {M : RawIncidence} {d : ℕ} (S A : Finset M.Atom)
    (D : M.SplittingData d) (w : q1217GoodWitness M) : Prop :=
  A = {w.first} ∧ M.pieceDegree S A w.first = 3 ∧ M.PieceFixedEndAt S A w.first w.fixed ∧
    match w.branch.val with
    | 0 => M.PriorAtom D A w.second ∧ |D.t w.first - D.t w.second| ≤ D.epsUpsilon
    | 1 => M.PieceEndAt S A w.first w.left ∧ M.PieceEndAt S A w.first w.right ∧
      M.portEdge w.left ≠ M.portEdge w.right ∧ (M.atomKind w.first = .O → ¬ M.SerialPortsAt w.left w.right) ∧
      dist (D.v (M.portEdge w.left)) (D.v (M.portEdge w.right)) ≤ D.epsUpsilon
    | 2 => M.PieceFreeEndAt S A w.first w.left ∧ M.PriorFreeEndOrBond D A w.second w.right ∧
      (M.atomKind w.first = .O → ¬ M.SerialPortsAt w.left w.fixed ∧ ¬ M.SerialPortsAt w.right w.fixed) ∧
      dist (D.x (M.portEdge w.left)) (D.x (M.portEdge w.right)) ≤ D.epsOneMinusUpsilon
    | 3 => M.PieceEndAt S A w.first w.left ∧ M.PieceEndAt S A w.first w.right ∧
      M.portEdge w.left ≠ M.portEdge w.right ∧ (M.atomKind w.first = .O → ¬ M.SerialPortsAt w.left w.right) ∧
      dist (D.x (M.portEdge w.left)) (D.x (M.portEdge w.right)) ≤ D.epsOneMinusUpsilon
    | 4 => M.PieceEndAt S A w.first w.left ∧ M.PieceEndAt S A w.first w.right ∧
      M.portEdge w.left ≠ M.portEdge w.right ∧ (M.atomKind w.first = .O → ¬ M.SerialPortsAt w.left w.right) ∧
      D.initialLink (M.portEdge w.left) (M.portEdge w.right)
    | _ => M.PieceFreeEndAt S A w.first w.left ∧ M.PriorFreeEndOrBond D A w.second w.right ∧
      (M.atomKind w.first = .O → ¬ M.SerialPortsAt w.left w.fixed ∧ ¬ M.SerialPortsAt w.right w.fixed) ∧
      D.initialLink (M.portEdge w.left) (M.portEdge w.right)

private def pairAWitness {M : RawIncidence} {d : ℕ} (S A : Finset M.Atom)
    (D : M.SplittingData d) (w : q1217GoodWitness M) : Prop :=
  M.PieceIsThirtyThreeA S A ∧ w.first ≠ w.second ∧ A = {w.first, w.second} ∧
    M.PieceFixedEndAt S A w.first w.fixed ∧ M.PieceFixedEndAt S A w.second w.left ∧
    match w.branch.val with
    | 0 => D.epsOneMinusUpsilon ≤ dist (D.x (M.portEdge w.fixed)) (D.x (M.portEdge w.left))
    | 1 => D.epsOneMinusUpsilon ≤ dist (D.v (M.portEdge w.fixed)) (D.v (M.portEdge w.left))
    | 2 => D.epsUpsilon ≤ |D.t w.first - D.t w.second|
    | _ => D.layer w.first ≠ D.layer w.second

private def pairBWitness {M : RawIncidence} {d : ℕ} (S A : Finset M.Atom)
    (D : M.SplittingData d) (w : q1217GoodWitness M) : Prop :=
  M.PieceIsThirtyThreeB S A ∧ w.first ≠ w.second ∧ A = {w.first, w.second} ∧
    M.atomKind w.first = .C ∧ M.atomKind w.second = .C ∧ (w.third = w.first ∨ w.third = w.second) ∧
    M.PieceEndAt S A w.third w.left ∧ M.PieceEndAt S A w.third w.right ∧
    M.portEdge w.left ≠ M.portEdge w.right ∧
    D.epsUpsilon ≤ dist (D.v (M.portEdge w.left)) (D.v (M.portEdge w.right)) ∧
    D.epsUpsilon ≤ |D.t w.first - D.t w.second|

private def pairFortyFourWitness {M : RawIncidence} {d : ℕ} (S A : Finset M.Atom)
    (D : M.SplittingData d) (w : q1217GoodWitness M) : Prop :=
  M.PieceIsFortyFour S A ∧ w.first ≠ w.second ∧ A = {w.first, w.second} ∧
    M.PieceFreeEndAt S A w.first w.fixed ∧ M.PieceFreeEndAt S A w.second w.left ∧
    M.IsThirtyThreeAAfterFixing S w.first w.second w.left ∧
    dist (D.x (M.portEdge w.fixed)) (D.x (M.portEdge w.left)) ≤ D.epsOneMinusUpsilon ∧
    dist (D.v (M.portEdge w.fixed)) (D.v (M.portEdge w.left)) ≤ D.epsOneMinusUpsilon

private def fourWitness {M : RawIncidence} {d : ℕ} (S A : Finset M.Atom)
    (D : M.SplittingData d) (w : q1217GoodWitness M) : Prop :=
  A = {w.first} ∧ M.pieceDegree S A w.first = 4 ∧
    match w.branch.val with
    | 0 => M.PieceEndAt S A w.first w.left ∧ M.PieceEndAt S A w.first w.right ∧
      M.portEdge w.left ≠ M.portEdge w.right ∧ (M.atomKind w.first = .O → ¬ M.SerialPortsAt w.left w.right) ∧
      dist (D.v (M.portEdge w.left)) (D.v (M.portEdge w.right)) ≤ D.epsUpsilon
    | 1 => M.PieceFreeEndAt S A w.first w.left ∧ M.PriorFreeEndOrBond D A w.second w.right ∧
      dist (D.x (M.portEdge w.left)) (D.x (M.portEdge w.right)) ≤ D.epsOneMinusUpsilon
    | 2 => M.PieceEndAt S A w.first w.left ∧ M.PieceEndAt S A w.first w.right ∧
      M.portEdge w.left ≠ M.portEdge w.right ∧ (M.atomKind w.first = .O → ¬ M.SerialPortsAt w.left w.right) ∧
      dist (D.x (M.portEdge w.left)) (D.x (M.portEdge w.right)) ≤ D.epsOneMinusUpsilon
    | 3 => M.PieceEndAt S A w.first w.left ∧ M.PieceEndAt S A w.first w.right ∧
      M.portEdge w.left ≠ M.portEdge w.right ∧ (M.atomKind w.first = .O → ¬ M.SerialPortsAt w.left w.right) ∧
      D.initialLink (M.portEdge w.left) (M.portEdge w.right)
    | _ => M.PieceFreeEndAt S A w.first w.left ∧ M.PriorFreeEndOrBond D A w.second w.right ∧
      D.initialLink (M.portEdge w.left) (M.portEdge w.right)

/-- One fully specified original clause, with no state-dependent
existential choice hidden in the physical good alternative. -/
def q1217GoodWitnessValid {M : RawIncidence} {d : ℕ} (S A : Finset M.Atom)
    (D : M.SplittingData d) (w : q1217GoodWitness M) : Prop :=
  match w.kind.val with
  | 0 => threeWitness S A D w
  | 1 => pairAWitness S A D w
  | 2 => pairBWitness S A D w
  | 3 => pairFortyFourWitness S A D w
  | _ => fourWitness S A D w

/-- Every original good piece has an actual finite witness carrying its
original atom and port identities and its chosen physical alternative. -/
theorem q1217_good_exists_witness {M : RawIncidence} {d : ℕ}
    (S A : Finset M.Atom) (D : M.SplittingData d) (good : M.IsGoodPiece S A D) :
    ∃ w : q1217GoodWitness M, q1217GoodWitnessValid S A D w := by
  rcases good with three | pairA | pairB | pairFortyFour | four
  · obtain ⟨n, singleton, degree, fixed, fixedAt, alternatives⟩ := three
    rcases alternatives with time | velocity | priorPosition | position | link | priorLink
    · obtain ⟨old, prior, close⟩ := time
      exact ⟨⟨0, 0, n, old, n, fixed, fixed, fixed⟩, singleton, degree, fixedAt, prior, close⟩
    · obtain ⟨left, right, leftAt, rightAt, distinct, serial, close⟩ := velocity
      exact ⟨⟨0, 1, n, n, n, fixed, left, right⟩, singleton, degree, fixedAt, leftAt, rightAt, distinct, serial, close⟩
    · obtain ⟨left, leftAt, old, right, prior, serial, close⟩ := priorPosition
      exact ⟨⟨0, 2, n, old, n, fixed, left, right⟩, singleton, degree, fixedAt, leftAt, prior, serial, close⟩
    · obtain ⟨left, right, leftAt, rightAt, distinct, serial, close⟩ := position
      exact ⟨⟨0, 3, n, n, n, fixed, left, right⟩, singleton, degree, fixedAt, leftAt, rightAt, distinct, serial, close⟩
    · obtain ⟨left, right, leftAt, rightAt, distinct, serial, linked⟩ := link
      exact ⟨⟨0, 4, n, n, n, fixed, left, right⟩, singleton, degree, fixedAt, leftAt, rightAt, distinct, serial, linked⟩
    · obtain ⟨left, leftAt, old, right, prior, serial, linked⟩ := priorLink
      exact ⟨⟨0, 5, n, old, n, fixed, left, right⟩, singleton, degree, fixedAt, leftAt, prior, serial, linked⟩
  · obtain ⟨shape, first, second, distinct, pair, fixed, left, fixedAt, leftAt, alternatives⟩ := pairA
    rcases alternatives with position | velocity | time | layer
    · exact ⟨⟨1, 0, first, second, first, fixed, left, left⟩, shape, distinct, pair, fixedAt, leftAt, position⟩
    · exact ⟨⟨1, 1, first, second, first, fixed, left, left⟩, shape, distinct, pair, fixedAt, leftAt, velocity⟩
    · exact ⟨⟨1, 2, first, second, first, fixed, left, left⟩, shape, distinct, pair, fixedAt, leftAt, time⟩
    · exact ⟨⟨1, 3, first, second, first, fixed, left, left⟩, shape, distinct, pair, fixedAt, leftAt, layer⟩
  · obtain ⟨shape, first, second, distinct, pair, firstC, secondC, ⟨third, which, left, right,
      leftAt, rightAt, different, far⟩, time⟩ := pairB
    exact ⟨⟨2, 0, first, second, third, left, left, right⟩, shape, distinct, pair, firstC, secondC,
      which, leftAt, rightAt, different, far, time⟩
  · obtain ⟨shape, first, second, distinct, pair, fixed, left, fixedAt, leftAt, afterFix, position, velocity⟩ := pairFortyFour
    exact ⟨⟨3, 0, first, second, first, fixed, left, left⟩, shape, distinct, pair, fixedAt, leftAt, afterFix, position, velocity⟩
  · obtain ⟨n, singleton, degree, alternatives⟩ := four
    rcases alternatives with velocity | priorPosition | position | link | priorLink
    · obtain ⟨left, right, leftAt, rightAt, distinct, serial, close⟩ := velocity
      exact ⟨⟨4, 0, n, n, n, left, left, right⟩, singleton, degree, leftAt, rightAt, distinct, serial, close⟩
    · obtain ⟨left, leftAt, old, right, prior, close⟩ := priorPosition
      exact ⟨⟨4, 1, n, old, n, left, left, right⟩, singleton, degree, leftAt, prior, close⟩
    · obtain ⟨left, right, leftAt, rightAt, distinct, serial, close⟩ := position
      exact ⟨⟨4, 2, n, n, n, left, left, right⟩, singleton, degree, leftAt, rightAt, distinct, serial, close⟩
    · obtain ⟨left, right, leftAt, rightAt, distinct, serial, linked⟩ := link
      exact ⟨⟨4, 3, n, n, n, left, left, right⟩, singleton, degree, leftAt, rightAt, distinct, serial, linked⟩
    · obtain ⟨left, leftAt, old, right, prior, linked⟩ := priorLink
      exact ⟨⟨4, 4, n, old, n, left, left, right⟩, singleton, degree, leftAt, prior, linked⟩

/-- A finite witness verifies exactly an original good piece. -/
theorem q1217_good_of_witness {M : RawIncidence} {d : ℕ}
    (S A : Finset M.Atom) (D : M.SplittingData d) (w : q1217GoodWitness M)
    (valid : q1217GoodWitnessValid S A D w) : M.IsGoodPiece S A D := by
  rcases w with ⟨kind, branch, first, second, third, fixed, left, right⟩
  fin_cases kind
  · obtain ⟨singleton, degree, fixedAt, alternative⟩ := valid
    refine Or.inl ⟨first, singleton, degree, fixed, fixedAt, ?_⟩
    fin_cases branch
    · exact Or.inl ⟨second, alternative⟩
    · exact Or.inr (Or.inl ⟨left, right, alternative⟩)
    · obtain ⟨leftAt, prior, serial, close⟩ := alternative
      exact Or.inr (Or.inr (Or.inl ⟨left, leftAt, second, right, prior, serial, close⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨left, right, alternative⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨left, right, alternative⟩))))
    · obtain ⟨leftAt, prior, serial, linked⟩ := alternative
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨left, leftAt, second, right, prior, serial, linked⟩))))
  · obtain ⟨shape, distinct, pair, fixedAt, leftAt, alternative⟩ := valid
    refine Or.inr (Or.inl ⟨shape, first, second, distinct, pair, fixed, left, fixedAt, leftAt, ?_⟩)
    fin_cases branch
    · exact Or.inl alternative
    · exact Or.inr (Or.inl alternative)
    · exact Or.inr (Or.inr (Or.inl alternative))
    · exact Or.inr (Or.inr (Or.inr alternative))
    · exact Or.inr (Or.inr (Or.inr alternative))
    · exact Or.inr (Or.inr (Or.inr alternative))
  · obtain ⟨shape, distinct, pair, firstC, secondC, which, leftAt, rightAt, different, far, time⟩ := valid
    exact Or.inr (Or.inr (Or.inl ⟨shape, first, second, distinct, pair, firstC, secondC,
      ⟨third, which, left, right, leftAt, rightAt, different, far⟩, time⟩))
  · obtain ⟨shape, distinct, pair, fixedAt, leftAt, afterFix, position, velocity⟩ := valid
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨shape, first, second, distinct, pair, fixed, left,
      fixedAt, leftAt, afterFix, position, velocity⟩)))
  · obtain ⟨singleton, degree, alternative⟩ := valid
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨first, singleton, degree, ?_⟩)))
    fin_cases branch
    · exact Or.inl ⟨left, right, alternative⟩
    · obtain ⟨leftAt, prior, close⟩ := alternative
      exact Or.inr (Or.inl ⟨left, leftAt, second, right, prior, close⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨left, right, alternative⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨left, right, alternative⟩)))
    · obtain ⟨leftAt, prior, linked⟩ := alternative
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨left, leftAt, second, right, prior, linked⟩)))
    · obtain ⟨leftAt, prior, linked⟩ := alternative
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨left, leftAt, second, right, prior, linked⟩)))

/-- Each specified original witness is a measurable event on actual
physical states with the SAME tally-generated cut history. -/
theorem q1217_actual_good_witness_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (S A : Finset M.Atom)
    (w : q1217GoodWitness M) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      q1217GoodWitnessValid S A (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) w} := by
  rcases w with ⟨kind, branch, first, second, third, fixed, left, right⟩
  fin_cases kind <;> fin_cases branch <;>
    unfold q1217GoodWitnessValid threeWitness pairAWitness pairBWitness pairFortyFourWitness fourWitness
      PriorAtom PriorFreeEndOrBond q1217_actual_tally_splittingData q1217PhysicalStateData
      SplittingData.epsUpsilon SplittingData.epsOneMinusUpsilon <;> measurability

end Boltzmann.HardSphere
