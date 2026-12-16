module

public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Literal descendant clock domains and the root cap

Locked arXiv:2408.07818v3, printed90--92, equations(9.86), (9.91) and
the root integration in(9.92). Every clock below remains a coordinate of
the SAME full real atom-time tuple. A root domain is equivalent to the
root lying between the original endpoints and every immediate child's
descendant domain lying between the lower endpoint and the root clock.

Strict parent inequalities propagate along the actual Parent paths. No
unique-parent or acyclicity hypothesis is needed for this pointwise
identity: overlapping child descendant sets impose simultaneous conditions,
not independent coordinate blocks. Their disjointness for later Fubini is
a separate structural fact. Cyclic constraints remain literal and may make
the domain empty. The one-layer endpoint identifies this domain with the
existing original strict time domain without changing clocks or layers.

No product measure, clock-volume formula, projected-domain bound, source
law, tree encoding or time-order enumeration is assumed or proved here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRootClockDomain

open Classical Set

noncomputable section

/-- Original layer-window and parent constraints on every actual reflexive
descendant of root, evaluated on the unchanged full real clock tuple. -/
def rootClockDomain (M : RawIncidence) (root : M.Atom) (a b : ℝ) :
    Set (Definition73RealAtomTimes M) :=
  {times |
    (∀ atom ∈ M.descendantsOf root, a < times atom ∧ times atom < b) ∧
      ∀ parent ∈ M.descendantsOf root, ∀ child ∈ M.descendantsOf root,
        M.Parent parent child → times child < times parent}

/-- Every proper descendant precedes its ancestor strictly in the same
clock tuple. Intermediate vertices remain in the actual descendant set. -/
theorem time_lt_of_precedes
    {M : RawIncidence} {root : M.Atom} {a b : ℝ}
    {times : Definition73RealAtomTimes M}
    (member : times ∈ rootClockDomain M root a b)
    {lower upper : M.Atom} (upperMember : upper ∈ M.descendantsOf root)
    (precedes : M.Precedes lower upper) : times lower < times upper := by
  change Relation.TransGen M.Parent upper lower at precedes
  revert upperMember
  induction precedes using Relation.TransGen.trans_induction_on with
  | @single upper lower step =>
      intro upperMember
      have lowerMember : lower ∈ M.descendantsOf root :=
        (M.mem_descendantsOf root lower).mpr
          (RawIncidence.IsDescendant.trans M (M.isDescendant_of_parent step)
            ((M.mem_descendantsOf root upper).mp upperMember))
      exact member.2 upper upperMember lower lowerMember step
  | @trans upper middle lower first second ihFirst ihSecond =>
      intro upperMember
      have middleMember : middle ∈ M.descendantsOf root :=
        (M.mem_descendantsOf root middle).mpr
          (RawIncidence.IsDescendant.trans M first.to_reflTransGen
            ((M.mem_descendantsOf root upper).mp upperMember))
      exact (ihSecond middleMember).trans (ihFirst upperMember)

/-- Exact root-coordinate domain decomposition. Child domains share the
same original clock tuple, with upper endpoint the literal root time. -/
theorem mem_rootClockDomain_iff_root_children
    (M : RawIncidence) (root : M.Atom) (a b : ℝ)
    (times : Definition73RealAtomTimes M) :
    times ∈ rootClockDomain M root a b ↔
      (a < times root ∧ times root < b) ∧
        ∀ child : M.Atom, M.Parent root child →
          times ∈ rootClockDomain M child a (times root) := by
  constructor
  · intro member
    refine ⟨member.1 root (M.self_mem_descendantsOf root), ?_⟩
    intro child childOfRoot
    have descend (atom : M.Atom) (belowChild : atom ∈ M.descendantsOf child) :
        atom ∈ M.descendantsOf root :=
      (M.mem_descendantsOf root atom).mpr
        (RawIncidence.IsDescendant.trans M
          ((M.mem_descendantsOf child atom).mp belowChild)
          (M.isDescendant_of_parent childOfRoot))
    refine ⟨?_, ?_⟩
    · intro atom belowChild
      have proper : M.Precedes atom root :=
        Relation.TransGen.head' childOfRoot
          ((M.mem_descendantsOf child atom).mp belowChild)
      exact ⟨(member.1 atom (descend atom belowChild)).1,
        time_lt_of_precedes member (M.self_mem_descendantsOf root) proper⟩
    · intro parent parentMember descendant descendantMember related
      exact member.2 parent (descend parent parentMember)
        descendant (descend descendant descendantMember) related
  · rintro ⟨rootBounds, children⟩
    refine ⟨?_, ?_⟩
    · intro atom atomMember
      have path : Relation.ReflTransGen M.Parent root atom :=
        (M.mem_descendantsOf root atom).mp atomMember
      rcases Relation.ReflTransGen.cases_head path with equal | ⟨child, step, rest⟩
      · simpa only [equal] using rootBounds
      · have bounds := (children child step).1 atom
          ((M.mem_descendantsOf child atom).mpr rest)
        exact ⟨bounds.1, bounds.2.trans rootBounds.2⟩
    · intro parent parentMember child childMember related
      have path : Relation.ReflTransGen M.Parent root parent :=
        (M.mem_descendantsOf root parent).mp parentMember
      rcases Relation.ReflTransGen.cases_head path with equal | ⟨first, step, rest⟩
      · subst parent
        exact ((children child related).1 child (M.self_mem_descendantsOf child)).2
      · have parentBelow : parent ∈ M.descendantsOf first :=
          (M.mem_descendantsOf first parent).mpr rest
        have childBelow : child ∈ M.descendantsOf first :=
          (M.mem_descendantsOf first child).mpr (Relation.ReflTransGen.tail rest related)
        exact (children first step).2 parent parentBelow child childBelow related

/-- The root domain is open in the actual finite product of real clocks. -/
theorem isOpen_rootClockDomain (M : RawIncidence) (root : M.Atom) (a b : ℝ) :
    IsOpen (rootClockDomain M root a b) := by
  unfold rootClockDomain
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun atom =>
    isOpen_iInter_of_finite fun _ => ?_).inter ?_
  · exact (isOpen_lt continuous_const (continuous_apply atom)).inter
      (isOpen_lt (continuous_apply atom) continuous_const)
  · refine isOpen_iInter_of_finite fun parent =>
      isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun child =>
      isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt (continuous_apply child) (continuous_apply parent)

theorem measurableSet_rootClockDomain (M : RawIncidence) (root : M.Atom) (a b : ℝ) :
    MeasurableSet (rootClockDomain M root a b) :=
  (isOpen_rootClockDomain M root a b).measurableSet

/-- In the actual rooted one-layer case, the root domain is exactly the
already-defined strict domain(7.5), with unchanged layer endpoints and tau. -/
theorem rootClockDomain_eq_realAssociatedTimeDomain_of_single_layer
    (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer) :
    rootClockDomain M root (((layer : ℝ) - 1) * (tau.1 : ℝ))
        ((layer : ℝ) * (tau.1 : ℝ)) =
      definition73RealAssociatedTimeDomain layers tau := by
  have allMember (atom : M.Atom) : atom ∈ M.descendantsOf root := by
    rw [allDescendants]
    exact Finset.mem_univ atom
  ext times
  constructor
  · intro member
    refine ⟨?_, ?_⟩
    · intro atom
      simpa only [singleLayer atom] using member.1 atom (allMember atom)
    · intro parent child related
      exact member.2 parent (allMember parent) child (allMember child) related
  · intro member
    refine ⟨?_, ?_⟩
    · intro atom _
      simpa only [singleLayer atom] using member.1 atom
    · intro parent _ child _ related
      exact member.2 parent child related

end

end Boltzmann.Molecule.ActualRootClockDomain
