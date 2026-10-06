module

public import Boltzmann.Molecule.Cutting.Prop132UpperPhaseGeometry

/-!
# The prescribed 2CONNUP pair preserves the actual focus geometry

A pair is analyzed as an upper singleton followed by the degree-two lower
partner. Their literal remainder is exactly the pair-cut UD partition.
The same proof starts the original frozen focus and preserves it at every
later highest selection, without a geometric output certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem ud_ext {U V : M.proposition1217UD}
    (state : U.state = V.state) (upper : U.upper = V.upper) (lower : U.lower = V.lower) : U = V := by
  cases U
  cases V
  cases state
  cases upper
  cases lower
  rfl

private theorem after_two_singletons (U : M.proposition1217UD) (m k : M.Atom) :
    (U.afterFreeCut {m}).afterFreeCut {k} = U.afterFreeCut {m, k} := by
  classical
  apply ud_ext
  · change (U.state \ {m}) \ {k} = U.state \ {m, k}
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · change (U.upper ∩ (U.state \ {m})) ∩ ((U.state \ {m}) \ {k}) = U.upper ∩ (U.state \ {m, k})
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · change (U.lower ∩ (U.state \ {m})) ∩ ((U.state \ {m}) \ {k}) = U.lower ∩ (U.state \ {m, k})
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The actual pair or singleton preserves all phase boundaries. The
hypotheses allow the first anchor's initial exceptional boundary, requiring
no-bottom only on the other upper focus atoms. -/
theorem p132_upper_cut_phaseGeometry
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD} {F B : Finset M.Atom}
    (lower : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (focusSubset : F ⊆ current.upper)
    (closed : ∀ a ∈ F, ∀ b ∈ current.upper, M.OvParentIn current.state a b → b ∈ F)
    (noTop : M.NoCTopFixedEndIn current.state (current.upper \ F))
    (lowerNoBottom : M.NoCBottomFixedEndIn current.state current.lower)
    {m : M.Atom} (highest : M.IsHighestIn F m)
    (noBottom : M.NoCBottomFixedEndIn current.state (F \ {m}))
    (cut : M.proposition132UpperCut source current.state m B) :
    M.proposition132UpperPhaseGeometry (current.afterFreeCut B) (F \ B) := by
  classical
  have first := p132_phaseGeometry_after_upper_singleton path noReverse focusSubset closed
    noTop lowerNoBottom highest noBottom
  cases cut with
  | single _ => exact first
  | @pair k mThree member kThree adjacent =>
      have kLower := p132_connection_lower_of_retained lower member
      have mUpper := focusSubset highest.1
      have different : k ≠ m := fun equal =>
        Finset.disjoint_left.mp current.disjoint_parts (equal ▸ mUpper) kLower
      have kState := proposition1217_lower_subset_state current kLower
      have drop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo kState different adjacent
      have kAfter : k ∈ (current.afterFreeCut {m}).lower :=
        Finset.mem_inter.mpr ⟨kLower, Finset.mem_sdiff.mpr ⟨kState, by simpa using different⟩⟩
      have degree : M.degreeIn (current.afterFreeCut {m}).state k = 2 := by
        change M.degreeIn (current.state \ {m}) k = 2
        rw [Finset.sdiff_singleton_eq_erase]
        omega
      have noReverseAfter : ∀ a ∈ (current.afterFreeCut {m}).lower,
          ∀ b ∈ (current.afterFreeCut {m}).upper, ¬ M.Parent a b := by
        intro a ha b hb
        exact noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
      have second := first.erase_lower_degreeTwo path acyclic regular top bottom noReverseAfter kAfter degree
      have focus : (F \ {m}) \ {k} = F \ {m, k} := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      simpa only [after_two_singletons, focus] using second

/-- At every later highest selection, the existing local geometry proves
preservation for the prescribed source-labelled cut. -/
theorem proposition132UpperPhaseGeometry.after_upper_cut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD} {F B : Finset M.Atom}
    (inv : M.proposition132UpperPhaseGeometry current F)
    (lower : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    {m : M.Atom} (highest : M.IsHighestIn F m)
    (cut : M.proposition132UpperCut source current.state m B) :
    M.proposition132UpperPhaseGeometry (current.afterFreeCut B) (F \ B) :=
  p132_upper_cut_phaseGeometry path acyclic regular noTwo top bottom lower noReverse
    inv.focus_subset inv.closed inv.noTop inv.lowerNoBottom highest
      (inv.noBottom.mono Finset.sdiff_subset) cut

/-- The literal frozen upper focus is started by its anchor, using the
canonical source boundary conditions and the strict focus degree-four fact. -/
theorem p132_phaseGeometry_after_first_cut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source current : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond current)
    (lower : current.lower = source.lower ∩ current.state)
    {n : M.Atom} (upper : n ∈ current.upper)
    (full : ∀ m ∈ M.proposition132UpperFocus current n \ {n}, M.degreeIn current.state m = 4)
    {B : Finset M.Atom} (cut : M.proposition132UpperCut source current.state n B) :
    M.proposition132UpperPhaseGeometry (current.afterFreeCut B)
      (M.proposition132UpperFocus current n \ B) := by
  classical
  have alive := proposition1217_upper_subset_state current upper
  have highestLive := p1218_stageFive_anchor_highest acyclic alive
  have highest : M.IsHighestIn (M.proposition132UpperFocus current n) n :=
    ⟨Finset.mem_inter.mpr ⟨upper, highestLive.1⟩,
      fun a ha => highestLive.2 a (Finset.mem_inter.mp ha).2⟩
  have noBottom : M.NoCBottomFixedEndIn current.state (M.proposition132UpperFocus current n \ {n}) := by
    intro p member _ _ fixed
    have empty := (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty top bottom current.state
      (M.portAtom p)).mp (full _ member)
    have portMember := (M.mem_fixedPortsIn current.state (M.portAtom p) p).mpr ⟨rfl, fixed⟩
    rw [empty] at portMember
    exact Finset.notMem_empty p portMember
  apply p132_upper_cut_phaseGeometry path acyclic regular noTwo top bottom lower
    canonical.1.2.2.2.2 Finset.inter_subset_left ?_
    (canonical.2.1.mono Finset.sdiff_subset) canonical.2.2 highest noBottom cut
  intro a ha b hb child
  exact Finset.mem_inter.mpr ⟨hb,
    p1218_stageFive_focus_of_ovChildIn path (Finset.mem_inter.mp ha).2 child⟩

end Boltzmann.Molecule.RawIncidence
