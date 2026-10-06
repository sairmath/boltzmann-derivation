module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoTwoMarks
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# Choosing a later anchor in the surviving source region

The original selected region need not remain connected or retain exactly
two degree-three atoms. For a new phase, its surviving carrier needs only
actual parent closure and an existing degree-three atom. Global lower
no-bottom and the completed degree-two cleanup then make every strict
live ancestor of a highest marked atom degree four.

The current partition is restricted by original atom identities. No new
canonical state, upper degree bound, detached molecule, or selected output
certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Restrict the actual UD partition to the specified surviving state. -/
noncomputable def proposition1217UD.restrictTo (U : M.proposition1217UD)
    (T : Finset M.Atom) (hTS : T ⊆ U.state) : M.proposition1217UD := by
  classical
  exact {
    state := T
    upper := U.upper ∩ T
    lower := U.lower ∩ T
    union_eq := by
      rw [← Finset.union_inter_distrib_right, U.union_eq]
      exact Finset.inter_eq_right.mpr hTS
    disjoint_parts := U.disjoint_parts.mono
      Finset.inter_subset_left Finset.inter_subset_left }

@[simp] theorem p1218_restrictTo_state (U : M.proposition1217UD)
    (T : Finset M.Atom) (hTS : T ⊆ U.state) :
    (U.restrictTo T hTS).state = T := rfl

@[simp] theorem p1218_restrictTo_upper (U : M.proposition1217UD)
    (T : Finset M.Atom) (hTS : T ⊆ U.state) :
    (U.restrictTo T hTS).upper = U.upper ∩ T := rfl

@[simp] theorem p1218_restrictTo_lower (U : M.proposition1217UD)
    (T : Finset M.Atom) (hTS : T ⊆ U.state) :
    (U.restrictTo T hTS).lower = U.lower ∩ T := rfl

/-- Restricting the actual layers preserves the original no-reverse law. -/
theorem p1218_noReverse_restrictTo {U : M.proposition1217UD}
    {T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    ∀ a ∈ (U.restrictTo T hTS).lower,
      ∀ b ∈ (U.restrictTo T hTS).upper, ¬ M.Parent a b := by
  intro a ha b hb
  exact hno a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1

/-- A surviving parent bond in a smaller state already survives in the
larger one, with its original edge identity unchanged. -/
theorem p1218_liveParent_mono {S T : Finset M.Atom} (subset : T ⊆ S)
    {a b : M.Atom} (parent : M.proposition1218LiveParent T a b) :
    M.proposition1218LiveParent S a b := by
  obtain ⟨e, intact, parent⟩ := parent
  exact ⟨e, intact.mono subset, parent⟩

/-- The surviving portion of a lower region remains in the current lower
layer, without identifying current degrees with degrees in that region. -/
theorem p1218_regionSubset_restrictTo {U : M.proposition1217UD}
    {A T : Finset M.Atom} (hTS : T ⊆ U.state) (hAL : A ⊆ U.lower) :
    A ∩ T ⊆ (U.restrictTo T hTS).lower := by
  intro a ha
  exact Finset.mem_inter.mpr ⟨hAL (Finset.mem_inter.mp ha).1,
    (Finset.mem_inter.mp ha).2⟩

/-- Parent closure of the original region passes to its surviving atoms
using actual intact bonds in the restricted whole state. -/
theorem p1218_regionClosed_restrictTo {U : M.proposition1217UD}
    {A T : Finset M.Atom} (hTS : T ⊆ U.state)
    (closed : ∀ x ∈ A, ∀ y ∈ U.lower,
      M.proposition1218LiveParent U.state y x → y ∈ A) :
    ∀ x ∈ A ∩ T, ∀ y ∈ (U.restrictTo T hTS).lower,
      M.proposition1218LiveParent (U.restrictTo T hTS).state y x → y ∈ A ∩ T := by
  intro x hx y hy parent
  obtain ⟨hyLower, hyT⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_inter.mpr
    ⟨closed x (Finset.mem_inter.mp hx).1 y hyLower
      (p1218_liveParent_mono hTS parent), hyT⟩

/-- The source properties of a new phase anchor, independent of connectedness
or the initial region's exact two-mark count. -/
structure proposition1218StageTwoNextAnchor (M : RawIncidence)
    (U : M.proposition1217UD) (A : Finset M.Atom) (n : M.Atom) : Prop where
  anchor_mem : n ∈ A
  anchor_degree : M.degreeIn U.state n = 3
  anchor_focus : n ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n
  focus_subset : M.proposition1218StageTwoLiveFocus U.state U.lower n ⊆ A
  live_highest : ∀ m ∈ A, M.degreeIn U.state m = 3 →
    ¬ Relation.TransGen (M.proposition1218StageTwoLiveUp U.state U.lower) n m
  others_four : ∀ m ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n},
    M.degreeIn U.state m = 4
  focus_noTop : M.NoCTopFixedEndIn U.state
    (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n})
  outside_noBottom : M.NoCBottomFixedEndIn U.state
    (U.lower \ (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n}))

/-- Initial selection supplies the same anchor data, with no attempt to
reconstruct its stronger two-mark region after later cuts. -/
theorem p1218_nextAnchor_of_initialSelection
    {U : M.proposition1217UD} {A : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n) :
    M.proposition1218StageTwoNextAnchor U A n :=
  ⟨selection.anchor_mem, selection.anchor_degree, selection.anchor_focus,
    selection.focus_subset, selection.live_highest, selection.others_four,
    selection.focus_noTop, selection.outside_noBottom⟩

/-- Actual parent closure contains every vertex on a live upward path. -/
theorem p1218_focus_subset_of_regionClosed
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (closed : ∀ x ∈ A, ∀ y ∈ U.lower,
      M.proposition1218LiveParent U.state y x → y ∈ A)
    {n : M.Atom} (hn : n ∈ A) :
    M.proposition1218StageTwoLiveFocus U.state U.lower n ⊆ A := by
  classical
  intro m hm
  have path := (Finset.mem_filter.mp hm).2
  clear hm
  induction path with
  | refl => exact hn
  | tail _ step ih => exact closed _ ih _ step.2.1 step.2.2

/-- The next anchor and all initial focus conditions are constructed from
the current source state. The mark premise is only nonemptiness, not a
selected anchor, phase execution, or quantitative output certificate. -/
theorem proposition1218_stageTwo_nextAnchor_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (noDegreeTwo : ∀ m ∈ U.lower, M.degreeIn U.state m ≠ 2)
    (hAL : A ⊆ U.lower)
    (closed : ∀ x ∈ A, ∀ y ∈ U.lower,
      M.proposition1218LiveParent U.state y x → y ∈ A)
    (nonempty : (A.filter fun a => M.degreeIn U.state a = 3).Nonempty) :
    ∃ n : M.Atom, M.proposition1218StageTwoNextAnchor U A n := by
  classical
  obtain ⟨n, highest⟩ := M.exists_isHighestIn hacyclic nonempty
  obtain ⟨hnA, hnThree⟩ := Finset.mem_filter.mp highest.1
  have focusSubset := p1218_focus_subset_of_regionClosed closed hnA
  have four : ∀ m ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n},
      M.degreeIn U.state m = 4 := by
    intro m hm
    obtain ⟨hmFocus, hmNotN⟩ := Finset.mem_sdiff.mp hm
    have hmLower := (Finset.mem_filter.mp hmFocus).1
    have path := (Finset.mem_filter.mp hmFocus).2
    have strict : Relation.TransGen (M.proposition1218StageTwoLiveUp U.state U.lower) n m :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp path).resolve_left
        (fun equal => hmNotN (Finset.mem_singleton.mpr equal))
    have notThree : M.degreeIn U.state m ≠ 3 := by
      intro three
      exact highest.2 m (Finset.mem_filter.mpr ⟨focusSubset hmFocus, three⟩)
        (p1218_precedes_of_liveUp strict)
    have lower := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state U hmLower) hmLower noBottom
    have notTwo := noDegreeTwo m hmLower
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state m
    omega
  refine ⟨n, hnA, hnThree, Finset.mem_filter.mpr
    ⟨hAL hnA, Relation.ReflTransGen.refl⟩, focusSubset, ?_, four, ?_,
    noBottom.mono Finset.sdiff_subset⟩
  · intro m hm three path
    exact highest.2 m (Finset.mem_filter.mpr ⟨hm, three⟩)
      (p1218_precedes_of_liveUp path)
  · intro p hp _ _ fixed
    have degree := four _ hp
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state (M.portAtom p)
    have empty : M.fixedPortsIn U.state (M.portAtom p) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have member := (M.mem_fixedPortsIn U.state (M.portAtom p) p).mpr ⟨rfl, fixed⟩
    rw [empty] at member
    exact Finset.notMem_empty p member

end Boltzmann.Molecule.RawIncidence
