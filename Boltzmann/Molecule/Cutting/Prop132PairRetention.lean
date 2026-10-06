module

public import Boltzmann.Molecule.Cutting.Prop132UpperCutGeometry
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRetention

/-!
# A 2CONNUP pair breaks relevant segments only through its upper atom

A lower degree-two atom cannot lie on an intact segment meeting upper,
using only lower no-bottom and no-reverse geometry. This remains true
inside an active upper focus, where global upper no-top is unavailable.
After the upper half of a pair is removed, its lower partner has degree
two, so the partner cannot break any additional upper-crossing segment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Lower degree two is incompatible with an intact segment reaching
upper, even during an active upper focus. No upper no-top premise is used. -/
theorem p132_lower_degreeTwo_not_mem_upper_segment
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n x : M.Atom} (lower : n ∈ U.lower) (degree : M.degreeIn U.state n = 2)
    (upper : x ∈ U.upper) {e : M.Edge} (intact : M.SegmentIntact U.state e)
    (xSegment : x ∈ M.segmentAtoms e) : n ∉ M.segmentAtoms e := by
  classical
  intro nSegment
  have different : x ≠ n := fun equal => Finset.disjoint_left.mp U.disjoint_parts (equal ▸ upper) lower
  have alive := proposition1217_lower_subset_state U lower
  obtain ⟨r, owner, same⟩ := (M.mem_segmentAtoms e n).mp nSegment
  have nonfixed := M.portForm_ne_fixed_on_segment path regular intact xSegment nSegment different same
  have rIntact : M.SegmentIntact U.state (M.portEdge r) := (M.segmentIntact_congr U.state same).mp intact
  cases kind : M.atomKind n with
  | O =>
      obtain ⟨q, serial, fixed⟩ := M.serialPartner_fixed_of_degreeIn_two
        path acyclic regular top bottom alive kind degree owner nonfixed
      have qSame := same.trans (M.sameMaximalOvSegment_of_serialPortsAt (owner ▸ kind) serial)
      exact M.portForm_ne_fixed_on_segment path regular intact xSegment nSegment different qSame fixed
  | C =>
      have side : M.portSide r = .bottom := by
        cases rSide : M.portSide r with
        | bottom => rfl
        | top => exact False.elim (nonfixed (p1218_topPort_fixed_of_degreeTwo_noBottom
            top bottom noBottom lower kind degree owner rSide))
      have xDifferent : x ≠ M.portAtom r := fun equal => different (equal.trans owner)
      have onR : x ∈ M.segmentAtoms (M.portEdge r) := by rw [← M.segmentAtoms_congr same]; exact xSegment
      have sees := M.seesAtom_of_cAtom_bottom path side (owner ▸ kind) onR xDifferent
      exact p1218_not_ovParentIn_lower_upper path noReverse lower upper
        ⟨r, owner, side, rIntact, different, sees⟩

/-- Removing such a lower degree-two atom preserves every currently
intact maximal segment with an upper witness. -/
theorem p132_lower_degreeTwo_preserves_upper_segment
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n x : M.Atom} (lower : n ∈ U.lower) (degree : M.degreeIn U.state n = 2)
    (upper : x ∈ U.upper) {e : M.Edge} (intact : M.SegmentIntact U.state e)
    (xSegment : x ∈ M.segmentAtoms e) : M.SegmentIntact (U.state \ {n}) e := by
  have absent := p132_lower_degreeTwo_not_mem_upper_segment path acyclic regular top bottom
    noReverse noBottom lower degree upper intact xSegment
  intro a member
  exact Finset.mem_sdiff.mpr ⟨intact member,
    fun equal => absent ((Finset.mem_singleton.mp equal) ▸ member)⟩

/-- The lower partner contributes no further broken upper-crossing label
beyond the upper singleton. This is a literal whole-state intactness
identity for the actual pair, not a numerical charging premise. -/
theorem p132_pair_breaks_segment_only_at_upper
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {m k : M.Atom} (upper : m ∈ U.upper) (lower : k ∈ U.lower)
    (degree : M.degreeIn U.state k = 3)
    (adjacent : M.OvParentIn U.state k m ∨ M.OvParentIn U.state m k)
    {e : M.Edge} (crossing : ∃ x ∈ U.upper, x ∈ M.segmentAtoms e) :
    M.SegmentIntact (U.state \ {m, k}) e ↔ M.SegmentIntact (U.state \ {m}) e := by
  classical
  constructor
  · intro intact a member
    obtain ⟨alive, notCut⟩ := Finset.mem_sdiff.mp (intact member)
    exact Finset.mem_sdiff.mpr ⟨alive, fun singleton => notCut
      (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp singleton)))⟩
  · intro intact
    let V := U.afterFreeCut {m}
    have different : k ≠ m := fun equal => Finset.disjoint_left.mp U.disjoint_parts (equal ▸ upper) lower
    have kAlive := proposition1217_lower_subset_state U lower
    have kLower : k ∈ V.lower := Finset.mem_inter.mpr ⟨lower,
      Finset.mem_sdiff.mpr ⟨kAlive, by simpa using different⟩⟩
    have drop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo kAlive different adjacent
    have kTwo : M.degreeIn V.state k = 2 := by
      change M.degreeIn (U.state \ {m}) k = 2
      rw [Finset.sdiff_singleton_eq_erase]
      omega
    have vReverse : ∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b :=
      fun a ha b hb => noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
    have vBottom : M.NoCBottomFixedEndIn V.state V.lower := by
      change M.NoCBottomFixedEndIn (U.state \ {m}) (U.lower ∩ (U.state \ {m}))
      rw [p1218_inter_sdiff_singleton_eq_erase (proposition1217_lower_subset_state U)]
      simpa only [Finset.sdiff_singleton_eq_erase] using p1218_noBottom_erase_upper path noReverse noBottom upper
    obtain ⟨x, xUpper, onSegment⟩ := crossing
    have xCurrent : x ∈ V.upper := Finset.mem_inter.mpr ⟨xUpper, intact onSegment⟩
    have retained := p132_lower_degreeTwo_preserves_upper_segment path acyclic regular top bottom
      vReverse vBottom kLower kTwo xCurrent intact onSegment
    intro a member
    obtain ⟨afterUpper, notK⟩ := Finset.mem_sdiff.mp (retained member)
    obtain ⟨alive, notM⟩ := Finset.mem_sdiff.mp afterUpper
    exact Finset.mem_sdiff.mpr ⟨alive, by
      simp only [Finset.mem_insert, Finset.mem_singleton] at notM notK ⊢
      exact not_or.mpr ⟨notM, notK⟩⟩

end Boltzmann.Molecule.RawIncidence
