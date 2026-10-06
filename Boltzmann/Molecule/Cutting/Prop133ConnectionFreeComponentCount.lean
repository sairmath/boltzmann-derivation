module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeActualMarks

/-!
# Native connection-free components inject into actual two-mark components

The whole native Reduction 2(ii) supplies an actual good crossing at each
original lower component. The surviving-bond hull argument then constructs
an actual post-upper-cut component with two marks. Different original
components supply different current components, giving the counting bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Whole-native Reduction 2(ii) provides a literal good source crossing
whose lower endpoint belongs to the specified original component. -/
theorem p133_native_lower_component_good_crossing
    {U : M.proposition1217UD} (whole : U.state = Finset.univ)
    (condition : M.proposition1217LowerComponentsCondition U) (c : M.BondComponent U.lower) :
    ∃ (e : M.Edge) (n : M.Atom), M.proposition1217LowerEndpoint U e n ∧
      n ∈ M.componentOfClass U.lower c ∧ M.proposition1217IsGoodUDConnection U e := by
  classical
  let b : M.AtomIn U.lower := Quotient.out c
  have represented : M.atomBondComponent U.lower b = c := Quotient.out_eq c
  have component {n : M.Atom} (same : M.proposition1217SameLowerComponent U n b.1) :
      n ∈ M.componentOfClass U.lower c := by
    have member := (p1218_sameLowerComponent_iff_mem b.2).mp same
    change n ∈ M.componentOfClass U.lower (M.atomBondComponent U.lower b) at member
    exact represented ▸ member
  have connected {a n : M.Atom}
      (first : M.proposition1217SameLowerComponent U a b.1)
      (last : M.proposition1217SameLowerComponent U n b.1) :
      M.proposition1217SameLowerComponent U a n := by
    obtain ⟨ha, hb, first⟩ := first
    obtain ⟨hn, _, last⟩ := last
    exact ⟨ha, hn, Relation.EqvGen.trans _ _ _ first (Relation.EqvGen.symm _ _ last)⟩
  have connection {e : M.Edge} {n : M.Atom}
      (endpoint : M.proposition1217LowerEndpoint U e n) : M.proposition1217IsUDConnection U e := by
    obtain ⟨lower, x, upper, via⟩ := endpoint
    exact ⟨whole.symm ▸ M.segmentIntact_univ e, x, upper, n, lower, via⟩
  rcases condition b.1 b.2 with pair | marked
  · obtain ⟨e, f, different, ⟨n, endpointE, sameN⟩, k, endpointF, sameK⟩ := pair
    exact ⟨e, n, endpointE, component sameN, connection endpointE,
      Or.inl ⟨f, different.symm, connection endpointF, n, k, endpointE, endpointF,
        connected sameN sameK⟩⟩
  · obtain ⟨⟨e, n, endpoint, sameN⟩, k, sameK, three⟩ := marked
    exact ⟨e, n, endpoint, component sameN, connection endpoint,
      Or.inr ⟨n, endpoint, k, connected sameK sameN, three⟩⟩

/-- Each original connection-free native component produces a mark in an
actual component containing at least two current degree-three atoms. -/
theorem p133_connection_free_native_actual_two_marks
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (whole : U.state = Finset.univ)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (condition : M.proposition1217LowerComponentsCondition U)
    (c : M.BondComponent U.lower) (absent : c ∉ M.proposition133ConnectionComponents U) :
    (M.componentOfClass U.lower c ∩ M.proposition1218StageTwoZ0 U.lower U.lower).Nonempty := by
  obtain ⟨e, n, endpoint, member, good⟩ := p133_native_lower_component_good_crossing whole condition c
  exact p133_connection_free_good_crossing_actual_two_marks path acyclic regular noTwo top bottom
    canonical c absent good endpoint member

/-- Actual surviving lower components with two or more degree-three atoms
after cutting the whole upper layer. -/
noncomputable def proposition133TwoMarkLowerComponents (M : RawIncidence)
    (U : M.proposition1217UD) : Finset (Finset M.Atom) := by
  classical
  exact (M.proposition1218StageTwoLowerComponents U.lower U.lower).filter fun C =>
    2 ≤ (C ∩ M.proposition1218StageTwoDegreeThree U.lower U.lower).card

/-- Different original connection-free components yield different actual
two-mark components, with the finite injection constructed internally. -/
theorem p133_connection_free_native_components_card_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (whole : U.state = Finset.univ)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (condition : M.proposition1217LowerComponentsCondition U) :
    ((Finset.univ : Finset (M.BondComponent U.lower)) \ M.proposition133ConnectionComponents U).card ≤
      (M.proposition133TwoMarkLowerComponents U).card := by
  classical
  let family := (Finset.univ : Finset (M.BondComponent U.lower)) \ M.proposition133ConnectionComponents U
  have witness (c : ↥family) := p133_connection_free_native_actual_two_marks
    path acyclic regular noTwo top bottom whole canonical condition c.val (Finset.mem_sdiff.mp c.property).2
  let atom (c : ↥family) : M.Atom := Classical.choose (witness c)
  have facts (c : ↥family) := Finset.mem_inter.mp (Classical.choose_spec (witness c))
  have lower (c : ↥family) : atom c ∈ U.lower :=
    M.componentOfClass_subset U.lower c.val (facts c).1
  have current (c : ↥family) :
      M.proposition1218StageTwoLowerComponent U.lower U.lower (atom c) ∈
        M.proposition133TwoMarkLowerComponents U := by
    exact Finset.mem_filter.mpr
      ⟨(p1218_mem_lowerComponents U.lower U.lower _).mpr ⟨atom c, lower c, rfl⟩,
        ((p1218_mem_stageTwoZ0 U.lower U.lower (atom c)).mp (facts c).2).2⟩
  let assign : ↥family → ↥(M.proposition133TwoMarkLowerComponents U) := fun c =>
    ⟨M.proposition1218StageTwoLowerComponent U.lower U.lower (atom c), current c⟩
  have injective : Function.Injective assign := by
    intro c d equal
    have components : M.proposition1218StageTwoLowerComponent U.lower U.lower (atom c) =
        M.proposition1218StageTwoLowerComponent U.lower U.lower (atom d) := congrArg Subtype.val equal
    have inOther : atom c ∈ M.proposition1218StageTwoLowerComponent U.lower U.lower (atom d) :=
      components ▸ p1218_lowerComponent_self (lower c)
    have both := p133_actual_lower_component_subset_original d.val (facts d).1 U.lower inOther
    obtain ⟨_, first⟩ := (M.mem_componentOfClass U.lower c.val (atom c)).mp (facts c).1
    obtain ⟨_, last⟩ := (M.mem_componentOfClass U.lower d.val (atom c)).mp both
    exact Subtype.ext (first.symm.trans last)
  have count := Fintype.card_le_of_injective assign injective
  simpa only [Fintype.card_coe] using count

end Boltzmann.Molecule.RawIncidence
