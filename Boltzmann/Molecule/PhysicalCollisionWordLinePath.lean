module

public import Boltzmann.Molecule.PhysicalCollisionWordAtomPresentation
public import Boltzmann.Molecule.PhysicalCollisionWordEdgePorts
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn

/-!
# Genuine particle-line paths of a physical collision word

Locked source: arXiv:2408.07818v3, Definition 3.1(1c), (2), (5a),
printed pages 25--26. The atoms on one physical particle are its original
participating event indices in increasing order. The edges are ALL its
literal gaps, from zero through its touch count. At each touch the incoming
and outgoing gaps are serial; an interior gap is the actual parent bond to
the next touch, not an abstract adjacency chosen from a cardinality.

The constructed traversal has exactly these edge and atom lists. Injective
finite naming and the strictly increasing event enumeration prove nodup;
the complete dependent gap carrier proves ownership coverage. Isolated
particles retain their single empty edge. Actual boundary ends and the
previously proved edge arities then give the original LinePathWellFormed.
No traversal, unique ends, path, acyclicity, layers or reduction is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})

/-- The SAME original gap-edge identity, including both boundary gaps. -/
def physicalCollisionWordGapEdge (particle : Fin N)
    (gap : Fin (physicalCollisionWordTouchCount word particle + 1)) :
    (physicalCollisionWordRawIncidence word).Edge :=
  physicalCollisionWordEdgeEquivIdentity word ⟨particle, gap⟩

/-- The actual increasing enumeration of this particle's participating events. -/
def physicalCollisionWordTouchEvent (particle : Fin N)
    (index : Fin (physicalCollisionWordTouchCount word particle)) : Fin word.length :=
  (physicalCollisionWordTouches word particle).orderEmbOfFin rfl index

/-- The original atom identity at the corresponding participating event. -/
def physicalCollisionWordTouchAtom (particle : Fin N)
    (index : Fin (physicalCollisionWordTouchCount word particle)) :
    (physicalCollisionWordRawIncidence word).Atom :=
  physicalCollisionWordAtomEquivIdentity word
    (physicalCollisionWordTouchEvent word particle index)

/-- Sorting never replaces the physical particle's original participating carrier. -/
theorem physicalCollisionWordTouchEvent_mem (particle : Fin N)
    (index : Fin (physicalCollisionWordTouchCount word particle)) :
    physicalCollisionWordTouchEvent word particle index ∈
      physicalCollisionWordTouches word particle :=
  (physicalCollisionWordTouches word particle).orderEmbOfFin_mem rfl index

/-- The touch enumeration preserves strict order of the original event identities. -/
theorem physicalCollisionWordTouchEvent_strictMono (particle : Fin N) :
    StrictMono (physicalCollisionWordTouchEvent word particle) :=
  ((physicalCollisionWordTouches word particle).orderEmbOfFin rfl).strictMono

/-- Gap naming is injective even for a particle with no events. -/
theorem physicalCollisionWordGapEdge_injective (particle : Fin N) :
    Function.Injective (physicalCollisionWordGapEdge word particle) := by
  intro first second same
  have gaps := (physicalCollisionWordEdgeEquivIdentity word).injective same
  exact Fin.ext (congrArg (fun edge : PhysicalCollisionWordEdge word => edge.2.val) gaps)

/-- Sorted original events give distinct original atom identities. -/
theorem physicalCollisionWordTouchAtom_injective (particle : Fin N) :
    Function.Injective (physicalCollisionWordTouchAtom word particle) :=
  (physicalCollisionWordAtomEquivIdentity word).injective.comp
    (physicalCollisionWordTouchEvent_strictMono word particle).injective

/-- At the k-th touch the literal gaps k and k+1 are serial at that SAME atom. -/
theorem physicalCollisionWordRawIncidence_serialAt_touch (particle : Fin N)
    (index : Fin (physicalCollisionWordTouchCount word particle)) :
    (physicalCollisionWordRawIncidence word).SerialAt
      (physicalCollisionWordTouchAtom word particle index)
      (physicalCollisionWordGapEdge word particle index.castSucc)
      (physicalCollisionWordGapEdge word particle index.succ) := by
  let event := physicalCollisionWordTouchEvent word particle index
  have member := physicalCollisionWordTouchEvent_mem word particle index
  obtain ⟨slot, owner⟩ : ∃ slot : Bool,
      physicalCollisionWordParticipant word event slot = particle := by
    rcases (Finset.mem_filter.mp member).2 with first | second
    · exact ⟨false, first⟩
    · exact ⟨true, second⟩
  have rank : physicalCollisionWordRank word event slot = index.val := by
    unfold physicalCollisionWordRank
    rw [owner]
    exact finiteTouchRank_orderEmbOfFin (physicalCollisionWordTouches word particle) index
  have bottomEdge : (physicalCollisionWordRawIncidence word).portEdge
      (physicalCollisionWordPortEquivIdentity word (event, slot, .bottom)) =
        physicalCollisionWordGapEdge word particle index.castSucc := by
    rw [physicalCollisionWordRawIncidence_portEdge_naming]
    apply congrArg (physicalCollisionWordEdgeEquivIdentity word)
    exact (physicalCollisionWordPortEdge_eq_iff word event slot .bottom
      ⟨particle, index.castSucc⟩).mpr ⟨owner, rank⟩
  have topEdge : (physicalCollisionWordRawIncidence word).portEdge
      (physicalCollisionWordPortEquivIdentity word (event, slot, .top)) =
        physicalCollisionWordGapEdge word particle index.succ := by
    rw [physicalCollisionWordRawIncidence_portEdge_naming]
    apply congrArg (physicalCollisionWordEdgeEquivIdentity word)
    exact (physicalCollisionWordPortEdge_eq_iff word event slot .top
      ⟨particle, index.succ⟩).mpr ⟨owner, congrArg (fun value : ℕ => value + 1) rank⟩
  refine ⟨⟨physicalCollisionWordPortEquivIdentity word (event, slot, .bottom),
    (physicalCollisionWordRawIncidence_serialPair word event slot).1, bottomEdge⟩,
    ⟨physicalCollisionWordPortEquivIdentity word (event, slot, .top),
      (physicalCollisionWordRawIncidence_serialPair word event slot).2.1, topEdge⟩, ?_⟩
  simp only [physicalCollisionWordGapEdge,
    physicalCollisionWordRawIncidence_lineOfEdge_naming]

/-- Consecutive touches are joined by the actual shared interior parent bond. -/
theorem physicalCollisionWordRawIncidence_parentVia_nextTouch (particle : Fin N)
    (first second : Fin (physicalCollisionWordTouchCount word particle))
    (next : first.val + 1 = second.val) :
    (physicalCollisionWordRawIncidence word).ParentVia
      (physicalCollisionWordGapEdge word particle first.succ)
      (physicalCollisionWordTouchAtom word particle second)
      (physicalCollisionWordTouchAtom word particle first) := by
  have positive : 0 < physicalCollisionWordTouchCount word particle := by
    have bound := first.isLt
    omega
  have interior : first.val + 1 < physicalCollisionWordTouchCount word particle := by
    rw [next]
    exact second.isLt
  have shared : second.castSucc = first.succ := Fin.ext next.symm
  refine ⟨?_, ?_, (physicalCollisionWordRawIncidence_serialAt_touch word particle first).2.1⟩
  · simp only [physicalCollisionWordGapEdge,
      physicalCollisionWordRawIncidence_edgeForm_naming, physicalCollisionWordEdgeForm]
    have nonzero : physicalCollisionWordTouchCount word particle ≠ 0 := by omega
    have notBoundary : ¬ (first.val + 1 = 0 ∨
        first.val + 1 = physicalCollisionWordTouchCount word particle) := by omega
    rw [ite_eq_right nonzero, Fin.val_succ, ite_eq_right notBoundary]
  · simpa only [shared] using
      (physicalCollisionWordRawIncidence_serialAt_touch word particle second).1

private theorem exists_indexed_lineTraversal {M : RawIncidence} :
    ∀ (count : ℕ) (positive : 0 < count)
      (edges : Fin (count + 1) → M.Edge) (atoms : Fin count → M.Atom),
      (∀ index, M.SerialAt (atoms index) (edges index.castSucc) (edges index.succ)) →
      (∀ first second : Fin count, first.val + 1 = second.val →
        M.ParentVia (edges first.succ) (atoms second) (atoms first)) →
      ∃ walk : M.LineTraversal (edges 0) (atoms ⟨0, positive⟩) (edges (Fin.last count)),
        walk.edges = List.ofFn edges ∧ walk.atoms = List.ofFn atoms := by
  intro count
  induction count with
  | zero => intro positive; omega
  | succ count ih =>
    intro positive edges atoms serial parent
    by_cases empty : count = 0
    · subst count
      refine ⟨.finish (serial 0), ?_, ?_⟩
      · simp only [RawIncidence.LineTraversal.edges, List.ofFn_succ, List.ofFn_zero]
        rfl
      · simp only [RawIncidence.LineTraversal.atoms, List.ofFn_succ, List.ofFn_zero]
        rfl
    · have restPositive : 0 < count := Nat.pos_of_ne_zero empty
      obtain ⟨rest, edgeList, atomList⟩ := ih restPositive
        (fun index => edges index.succ) (fun index => atoms index.succ)
        (fun index => serial index.succ)
        (by
          intro first second next
          apply parent first.succ second.succ
          change first.val + 1 + 1 = second.val + 1
          omega)
      refine ⟨.step (serial 0) (parent 0 (Fin.succ ⟨0, restPositive⟩) rfl) rest, ?_, ?_⟩
      · change edges 0 :: rest.edges = List.ofFn edges
        exact (congrArg (List.cons (edges 0)) edgeList).trans List.ofFn_succ.symm
      · change atoms 0 :: rest.atoms = List.ofFn atoms
        exact (congrArg (List.cons (atoms 0)) atomList).trans List.ofFn_succ.symm

/-- An actual nonempty traversal, with the EXACT full gap list and sorted atom list. -/
theorem physicalCollisionWordRawIncidence_exists_lineTraversal (particle : Fin N)
    (positive : 0 < physicalCollisionWordTouchCount word particle) :
    ∃ walk : (physicalCollisionWordRawIncidence word).LineTraversal
      (physicalCollisionWordGapEdge word particle 0)
      (physicalCollisionWordTouchAtom word particle ⟨0, positive⟩)
      (physicalCollisionWordGapEdge word particle
        (Fin.last (physicalCollisionWordTouchCount word particle))),
      walk.edges = List.ofFn (physicalCollisionWordGapEdge word particle) ∧
      walk.atoms = List.ofFn (physicalCollisionWordTouchAtom word particle) ∧
      walk.edges.Nodup ∧ walk.atoms.Nodup ∧
      walk.edges.toFinset = (physicalCollisionWordRawIncidence word).edgesOfLine
        (physicalCollisionWordLineEquivIdentity word particle) := by
  obtain ⟨walk, edgeList, atomList⟩ := exists_indexed_lineTraversal
    (physicalCollisionWordTouchCount word particle) positive
    (physicalCollisionWordGapEdge word particle) (physicalCollisionWordTouchAtom word particle)
    (physicalCollisionWordRawIncidence_serialAt_touch word particle)
    (physicalCollisionWordRawIncidence_parentVia_nextTouch word particle)
  refine ⟨walk, edgeList, atomList, ?_, ?_, ?_⟩
  · rw [edgeList]
    exact List.nodup_ofFn.mpr (physicalCollisionWordGapEdge_injective word particle)
  · rw [atomList]
    exact List.nodup_ofFn.mpr (physicalCollisionWordTouchAtom_injective word particle)
  · ext edge
    rw [edgeList, List.mem_toFinset, List.mem_ofFn']
    calc
      _ ↔ (physicalCollisionWordRawIncidence word).lineOfEdge edge =
          physicalCollisionWordLineEquivIdentity word particle := by
        constructor
        · rintro ⟨gap, rfl⟩
          exact physicalCollisionWordRawIncidence_lineOfEdge_naming word ⟨particle, gap⟩
        · intro owner
          obtain ⟨⟨actualParticle, gap⟩, rfl⟩ :=
            (physicalCollisionWordEdgeEquivIdentity word).surjective edge
          rw [physicalCollisionWordRawIncidence_lineOfEdge_naming] at owner
          have same := (physicalCollisionWordLineEquivIdentity word).injective owner
          dsimp only at same
          subst actualParticle
          exact ⟨gap, rfl⟩
      _ ↔ _ := ((physicalCollisionWordRawIncidence word).mem_edgesOfLine _ edge).symm

private theorem physicalCollisionWord_boundaryEnds (particle : Fin N)
    (positive : 0 < physicalCollisionWordTouchCount word particle) :
    (physicalCollisionWordRawIncidence word).IsBottomEnd
        (physicalCollisionWordGapEdge word particle 0) ∧
      (physicalCollisionWordRawIncidence word).IsTopEnd
        (physicalCollisionWordGapEdge word particle
          (Fin.last (physicalCollisionWordTouchCount word particle))) ∧
      (physicalCollisionWordRawIncidence word).edgeForm
        (physicalCollisionWordGapEdge word particle 0) ≠ .emptyEnd ∧
      (physicalCollisionWordRawIncidence word).edgeForm
        (physicalCollisionWordGapEdge word particle
          (Fin.last (physicalCollisionWordTouchCount word particle))) ≠ .emptyEnd := by
  have lowerForm : (physicalCollisionWordRawIncidence word).edgeForm
      (physicalCollisionWordGapEdge word particle 0) = .nonemptyEnd .free := by
    simp [physicalCollisionWordGapEdge, physicalCollisionWordEdgeForm, Nat.ne_of_gt positive]
  have upperForm : (physicalCollisionWordRawIncidence word).edgeForm
      (physicalCollisionWordGapEdge word particle
        (Fin.last (physicalCollisionWordTouchCount word particle))) = .nonemptyEnd .free := by
    simp [physicalCollisionWordGapEdge, physicalCollisionWordEdgeForm, Nat.ne_of_gt positive]
  refine ⟨?_, ?_, by simp only [lowerForm, ne_eq, reduceCtorEq, not_false_eq_true],
    by simp only [upperForm, ne_eq, reduceCtorEq, not_false_eq_true]⟩
  · apply ((physicalCollisionWordRawIncidence word).isBottomEnd_iff _).mpr
    refine ⟨(physicalCollisionWordRawIncidence word).mem_endEdges _ |>.mpr (Or.inl lowerForm),
      Or.inr ?_⟩
    obtain ⟨port, member, _⟩ :=
      (physicalCollisionWordRawIncidence_existsUnique_portOnSide_iff word
        ⟨particle, 0⟩ .bottom).mpr positive
    have data := ((physicalCollisionWordRawIncidence word).mem_portsOfEdgeOnSide _ _ _).mp member
    exact ⟨port, ((physicalCollisionWordRawIncidence word).mem_portsOfEdge _ _).mpr data.1, data.2⟩
  · apply ((physicalCollisionWordRawIncidence word).isTopEnd_iff _).mpr
    refine ⟨(physicalCollisionWordRawIncidence word).mem_endEdges _ |>.mpr (Or.inl upperForm),
      Or.inr ?_⟩
    obtain ⟨port, member, _⟩ :=
      (physicalCollisionWordRawIncidence_existsUnique_portOnSide_iff word
        ⟨particle, Fin.last (physicalCollisionWordTouchCount word particle)⟩ .top).mpr positive
    have data := ((physicalCollisionWordRawIncidence word).mem_portsOfEdgeOnSide _ _ _).mp member
    exact ⟨port, ((physicalCollisionWordRawIncidence word).mem_portsOfEdge _ _).mpr data.1, data.2⟩

/-- The original FULL line-path certificate is derived for every physical line. -/
theorem physicalCollisionWordRawIncidence_linePathWellFormed :
    (physicalCollisionWordRawIncidence word).LinePathWellFormed := by
  apply (physicalCollisionWordRawIncidence word).linePathWellFormed_of_traversalAlternatives
    (physicalCollisionWordRawIncidence_bondOrientationWellFormed word)
    (physicalCollisionWordRawIncidence_nonemptyEndsHaveOnePort word)
    (physicalCollisionWordRawIncidence_emptyEndsHaveNoPorts word)
  intro line
  obtain ⟨particle, rfl⟩ := (physicalCollisionWordLineEquivIdentity word).surjective line
  by_cases empty : physicalCollisionWordTouchCount word particle = 0
  · left
    refine ⟨physicalCollisionWordGapEdge word particle 0,
      physicalCollisionWordRawIncidence_emptyEdge_form word particle empty, ?_⟩
    ext edge
    exact ((physicalCollisionWordRawIncidence word).mem_edgesOfLine _ edge).trans
      ((physicalCollisionWordRawIncidence_isolatedLine_fiber word particle empty edge).trans
        Finset.mem_singleton.symm)
  · right
    have positive := Nat.pos_of_ne_zero empty
    obtain ⟨walk, _, _, edgeNodup, atomNodup, coverage⟩ :=
      physicalCollisionWordRawIncidence_exists_lineTraversal word particle positive
    rcases physicalCollisionWord_boundaryEnds word particle positive with
      ⟨lower, upper, lowerNonempty, upperNonempty⟩
    exact ⟨_, _, _, walk, lower, upper, lowerNonempty, upperNonempty,
      edgeNodup, atomNodup, coverage⟩

end

end Boltzmann.Molecule
