module

public import Boltzmann.Molecule.Cutting.Prop132TwoConnections
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstShapes
public import Boltzmann.Molecule.Cutting.PieceShape

/-!
# The fixed original connection set and actual 2CONNUP upper cut

Definition 13.1 fixes M1 and M2 before preprocessing. The first set records
a degree-three lower atom with an intact upper crossing and no other
lower degree-three atom between the displayed endpoints on that segment.
Step (4) searches this fixed union, but tests survival, degree and
ov-adjacency in the current whole state. Every resulting pair is 33A.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original M1 predicate, with the intermediate-atom clause on the
same intact maximal segment as its upper and lower endpoints. -/
def proposition132LowerOneConnection (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Prop :=
  n ∈ U.lower ∧ M.degreeIn U.state n = 3 ∧
    ∃ e : M.Edge, M.SegmentIntact U.state e ∧ n ∈ M.segmentAtoms e ∧
      ∃ m ∈ U.upper, m ∈ M.segmentAtoms e ∧
        ∀ k ∈ U.lower, k ∈ M.segmentAtoms e →
          M.OvParentIn U.state m k → M.OvParentIn U.state k n →
            M.degreeIn U.state k ≠ 3

/-- M1 is selected in the original source, before any cuts. -/
noncomputable def proposition132LowerOneConnections (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom :=
  U.lower.filter (M.proposition132LowerOneConnection U)

/-- The fixed M2conn union from Definition 13.1. -/
noncomputable def proposition132Connections (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom :=
  M.proposition132LowerOneConnections U ∪ M.proposition132LowerTwoConnections U

/-- Both original selections lie in the original lower carrier. -/
theorem p132_connections_subset_lower (U : M.proposition1217UD) :
    M.proposition132Connections U ⊆ U.lower := by
  intro a member
  rcases Finset.mem_union.mp member with one | two
  · exact (Finset.mem_filter.mp one).1
  · exact p132_lowerTwoConnections_subset U two

/-- The pair branch uses the fixed original connection set, testing both
whole-state degrees and the actual currently intact ov-adjacency. -/
def proposition132UpperHasPair (M : RawIncidence)
    (source : M.proposition1217UD) (S : Finset M.Atom) (m : M.Atom) : Prop :=
  M.degreeIn S m = 3 ∧ ∃ k ∈ M.proposition132Connections source ∩ S,
    M.degreeIn S k = 3 ∧ (M.OvParentIn S k m ∨ M.OvParentIn S m k)

/-- One literal step of Definition 13.1(4). The singleton branch is
allowed exactly when the prescribed pair search fails. -/
inductive proposition132UpperCut (M : RawIncidence)
    (source : M.proposition1217UD) (S : Finset M.Atom) (m : M.Atom) : Finset M.Atom → Prop
  | single (noPair : ¬ M.proposition132UpperHasPair source S m) :
      proposition132UpperCut M source S m {m}
  | pair {k : M.Atom} (mThree : M.degreeIn S m = 3)
      (member : k ∈ M.proposition132Connections source ∩ S)
      (kThree : M.degreeIn S k = 3)
      (adjacent : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
      proposition132UpperCut M source S m {m, k}

/-- The prescribed local branch always exists. -/
theorem p132_upper_cut_exists (source : M.proposition1217UD)
    (S : Finset M.Atom) (m : M.Atom) :
    ∃ B, M.proposition132UpperCut source S m B := by
  by_cases hasPair : M.proposition132UpperHasPair source S m
  · obtain ⟨mThree, k, member, kThree, adjacent⟩ := hasPair
    exact ⟨{m, k}, .pair mThree member kThree adjacent⟩
  · exact ⟨{m}, .single hasPair⟩

/-- Every selected piece contains its chosen upper atom and is contained
in the actual whole state. -/
theorem p132_upper_cut_members {source : M.proposition1217UD}
    {S B : Finset M.Atom} {m : M.Atom} (alive : m ∈ S)
    (cut : M.proposition132UpperCut source S m B) : m ∈ B ∧ B ⊆ S := by
  cases cut with
  | single _ => exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr alive⟩
  | pair _ member _ _ =>
      exact ⟨Finset.mem_insert_self _ _, Finset.insert_subset_iff.mpr
        ⟨alive, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp member).2⟩⟩

/-- A retained original connection is lower in the literal current
partition; no new connection set is computed after preprocessing. -/
theorem p132_connection_lower_of_retained
    {source current : M.proposition1217UD}
    (lower : current.lower = source.lower ∩ current.state)
    {k : M.Atom} (member : k ∈ M.proposition132Connections source ∩ current.state) :
    k ∈ current.lower := by
  rw [lower]
  exact Finset.mem_inter.mpr
    ⟨p132_connections_subset_lower source (Finset.mem_inter.mp member).1,
      (Finset.mem_inter.mp member).2⟩

/-- Every prescribed cut has a Two, Three, Four or 33A shape in its actual
current whole state. The pair classification uses lower no-bottom and
no-reverse geometry, including ordinary O-atoms. -/
theorem p132_upper_cut_pieceShape
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD} {F B : Finset M.Atom}
    (lower : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    (mono : M.MonoProperty (⟨current.state, F, ∅⟩ : UpState M))
    {m : M.Atom} (upper : m ∈ current.upper)
    (cut : M.proposition132UpperCut source current.state m B) :
    M.PieceIsTwo current.state B ∨ M.PieceIsThree current.state B ∨
      M.PieceIsFour current.state B ∨ M.PieceIsThirtyThreeA current.state B := by
  cases cut with
  | single _ =>
      rcases M.pieceShape_singleton path acyclic regular top bottom mono
        (proposition1217_upper_subset_state current upper) with two | three | four
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
  | pair mThree member kThree adjacent =>
      have kLower := p132_connection_lower_of_retained lower member
      have parent := adjacent.resolve_left (p1218_not_ovParentIn_lower_upper path noReverse kLower upper)
      exact Or.inr (Or.inr (Or.inr (p1218_pieceIsThirtyThreeA_of_lower_ovParent
        path acyclic regular noTwo noBottom kLower mThree kThree parent)))

/-- Every actual selected step is elementary; this is derived from its
selection rule and geometry, not supplied as an output certificate. -/
theorem p132_upper_cut_elementary
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD} {F B : Finset M.Atom}
    (lower : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    (mono : M.MonoProperty (⟨current.state, F, ∅⟩ : UpState M))
    {m : M.Atom} (upper : m ∈ current.upper)
    (cut : M.proposition132UpperCut source current.state m B) :
    M.PieceIsElementary current.state B := by
  rcases p132_upper_cut_pieceShape path acyclic regular noTwo top bottom
    lower noReverse noBottom mono upper cut with two | three | four | pair
  · exact M.pieceIsElementary_of_pieceIsTwo two
  · exact M.pieceIsElementary_of_pieceIsThree three
  · exact M.pieceIsElementary_of_pieceIsFour four
  · exact M.pieceIsElementary_of_pieceIsThirtyThreeA pair

end Boltzmann.Molecule.RawIncidence
