module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedCarrier

/-!
# The actual serial O atoms in SELECT's allowed carrier

Definition 13.10 restricts intermediate O atoms to the selected lower
carrier. The existing SELECT graph reads adjacency in the whole current
state and restricts its displayed vertices separately. These lemmas show
that, on an actual union of lower components, each such adjacency has its
original serial witnesses in that same carrier.

The proofs retain the original port, edges, O atoms and serial incidences.
Intactness is always evaluated in the whole current state. They do not
require an entire maximal ov-segment to lie in lower, or replace current
adjacency by adjacency after cutting the upper carrier as free.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- An original serial passage whose witnessing O atom belongs to the
allowed carrier. The edge identities and serial incidence are unchanged. -/
def proposition1218StageThreeSelectOSerialWithin (M : RawIncidence)
    (L : Finset M.Atom) (e f : M.Edge) : Prop :=
  ∃ o ∈ L, M.atomKind o = .O ∧ M.SerialAt o e f

/-- Starting at a lower parent, the original intact chain has every
serial O witness in lower. No lower-endpoint assumption is needed. -/
theorem p1218_selectOSerialWithin_lower
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e f : M.Edge} (chain : Relation.ReflTransGen M.OSerialNext e f) :
    ∀ a : M.Atom, M.EdgeAtAtomOnSide a .bottom f →
      M.SegmentIntact U.state f → a ∈ U.lower →
      Relation.ReflTransGen
        (M.proposition1218StageThreeSelectOSerialWithin U.lower) e f := by
  induction chain with
  | refl =>
      intro _ _ _ _
      exact Relation.ReflTransGen.refl
  | @tail g f' _ step ih =>
      intro a atParent intact haLower
      have same := M.sameMaximalOvSegment_of_oSerialNext step
      obtain ⟨o, kind, serial⟩ := step
      have hoLower := p1218_lower_of_intact_oSerialChain hpath hno
        Relation.ReflTransGen.refl o a serial.2.1 atParent intact haLower
      have intactPrefix : M.SegmentIntact U.state g :=
        (M.segmentIntact_congr U.state same).mpr intact
      exact Relation.ReflTransGen.tail (ih o serial.1 intactPrefix hoLower)
        ⟨o, hoLower, kind, serial⟩

/-- Saturation by actual lower components retains each original serial
O witness in the selected hull containing the parent. -/
theorem p1218_selectOSerialWithin_hull
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (A : Finset M.Atom)
    {e f : M.Edge} (chain : Relation.ReflTransGen M.OSerialNext e f) :
    ∀ a : M.Atom, M.EdgeAtAtomOnSide a .bottom f →
      M.SegmentIntact U.state f →
      a ∈ M.proposition1218StageTwoComponentHull U.state U.lower A →
      Relation.ReflTransGen
        (M.proposition1218StageThreeSelectOSerialWithin
          (M.proposition1218StageTwoComponentHull U.state U.lower A)) e f := by
  induction chain with
  | refl =>
      intro _ _ _ _
      exact Relation.ReflTransGen.refl
  | @tail g f' _ step ih =>
      intro a atParent intact haHull
      have same := M.sameMaximalOvSegment_of_oSerialNext step
      obtain ⟨o, kind, serial⟩ := step
      have haLower := p1218_componentHull_subset U.state U.lower A haHull
      obtain ⟨hoLower, connected⟩ := p1218_lower_connected_of_intact_oSerialChain
        hpath hno Relation.ReflTransGen.refl o a serial.2.1 atParent intact haLower
      have inComponent : o ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a :=
        (p1218_mem_lowerComponent U.state U.lower a o).mpr ⟨haLower, hoLower, connected⟩
      have hoHull := p1218_lowerComponent_subset_componentHull haHull inComponent
      have intactPrefix : M.SegmentIntact U.state g :=
        (M.segmentIntact_congr U.state same).mpr intact
      exact Relation.ReflTransGen.tail (ih o serial.1 intactPrefix hoHull)
        ⟨o, hoHull, kind, serial⟩

/-- Current ov-parenthood with the same port and lower edge, requiring
only the original serial O witnesses to stay in the allowed carrier. -/
def proposition1218StageThreeSelectOvParentWithin (M : RawIncidence)
    (S L : Finset M.Atom) (a b : M.Atom) : Prop :=
  ∃ p : M.Port,
    M.portAtom p = a ∧ M.portSide p = .bottom ∧
    M.SegmentIntact S (M.portEdge p) ∧ b ≠ a ∧
    ∃ low : M.Edge,
      M.EdgeAtAtomOnSide b .top low ∧
      Relation.ReflTransGen
        (M.proposition1218StageThreeSelectOSerialWithin L) low (M.portEdge p)

/-- On a parent in an actual selected hull, whole-current-state ov-parenthood
is exactly its original witness with every intermediate O atom in that hull. -/
theorem p1218_selectOvParentWithin_hull_iff
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (A : Finset M.Atom) {a b : M.Atom}
    (ha : a ∈ M.proposition1218StageTwoComponentHull U.state U.lower A) :
    M.OvParentIn U.state a b ↔
      M.proposition1218StageThreeSelectOvParentWithin U.state
        (M.proposition1218StageTwoComponentHull U.state U.lower A) a b := by
  constructor
  · rintro ⟨p, hpAtom, hpSide, intact, different, sees⟩
    rcases sees with ⟨_, low, atChild, chain⟩ | ⟨hside, _⟩
    · have atParent : M.EdgeAtAtomOnSide a .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpAtom, hpSide, rfl⟩
      exact ⟨p, hpAtom, hpSide, intact, different, low, atChild,
        p1218_selectOSerialWithin_hull hpath hno A chain a atParent intact ha⟩
    · exact Side.noConfusion (hpSide.symm.trans hside)
  · rintro ⟨p, hpAtom, hpSide, intact, different, low, atChild, chain⟩
    have original : Relation.ReflTransGen M.OSerialNext low (M.portEdge p) := by
      apply Relation.ReflTransGen.mono ?_ _ _ chain
      intro x y step
      obtain ⟨o, _, kind, serial⟩ := step
      exact ⟨o, kind, serial⟩
    exact ⟨p, hpAtom, hpSide, intact, different, Or.inl ⟨hpSide, low, atChild, original⟩⟩

end Boltzmann.Molecule.RawIncidence
