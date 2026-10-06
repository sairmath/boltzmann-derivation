module

public import Boltzmann.Molecule.Cutting.Prop1218MainudGoodCrossing

/-!
# Original good crossings: actual lost segments and two-mark representatives

Separate precisely the original good crossing segments whose original
lower atoms were not all retained. Every other crossing supplies a current
two-mark representative by the geometric path argument. The unique fixed
port argument preserves the original edge identity and makes the chosen
representatives injective. Bounding the actual lost-segment set along the
upper algorithm is a separate obligation, not a numerical premise here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original good UD crossing segments with at least one original lower
atom absent from the displayed surviving state. This keeps original edge
identities and records actual lower loss on the whole maximal segment. -/
noncomputable def proposition1218MainudLostLowerCrossings (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom) : Finset M.Edge :=
  (M.proposition1218GoodUDConnections U).filter fun e => ¬ M.segmentAtoms e ∩ U.lower ⊆ S

/-- Original good connections are bounded by actual two-mark atoms plus
the exact set of crossings that lost a lower segment atom. All retained
representatives and their injectivity follow from source geometry; the
lost-set size is not replaced by an assumed atom-count charge. -/
theorem p1218_mainud_goodUD_card_le_two_marks_add_lost
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (originalDegrees : ∀ a ∈ U.lower, 3 ≤ M.degreeIn U.state a)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S) :
    (M.proposition1218GoodUDConnections U).card ≤
      (M.proposition1218StageTwoZ0 S S).card + (M.proposition1218MainudLostLowerCrossings U S).card := by
  classical
  let E := (M.proposition1218GoodUDConnections U).filter fun e => M.segmentAtoms e ∩ U.lower ⊆ S
  let Z := M.proposition1218StageTwoZ0 S S
  have good (e : ↥E) : M.proposition1217IsGoodUDConnection U e.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp e.property).1).2
  have witness (e : ↥E) : (M.segmentAtoms e.val ∩ Z).Nonempty :=
    p1218_mainud_good_crossing_two_mark_exists path regular top bottom noReverse originalDegrees
      inside proper (good e) (Finset.mem_filter.mp e.property).2
  let f (e : ↥E) : ↥Z := ⟨Classical.choose (witness e),
    (Finset.mem_inter.mp (Classical.choose_spec (witness e))).2⟩
  have onSegment (e : ↥E) : (f e).val ∈ M.segmentAtoms e.val :=
    (Finset.mem_inter.mp (Classical.choose_spec (witness e))).1
  have injective : Function.Injective f := by
    intro e g equal
    have atoms : (f e).val = (f g).val := congrArg Subtype.val equal
    have mark := (p1218_mem_stageTwoZ0 S S (f e).val).mp (f e).property
    have alive := (p1218_mem_stageTwoDegreeThree S S (f e).val).mp mark.1
    exact Subtype.ext (p1218_mainud_original_connections_through_survivor_unique
      path regular top bottom noReverse inside proper (good e).1 (good g).1 alive.1
      (onSegment e) (atoms.symm ▸ onSegment g))
  have retainedCount : E.card ≤ Z.card := Finset.card_le_card_of_injective injective
  have retained : M.proposition1218GoodUDConnections U \ M.proposition1218MainudLostLowerCrossings U S ⊆ E := by
    intro e member
    obtain ⟨original, notLost⟩ := Finset.mem_sdiff.mp member
    refine Finset.mem_filter.mpr ⟨original, ?_⟩
    by_contra missing
    exact notLost (Finset.mem_filter.mpr ⟨original, missing⟩)
  exact (proposition1218_card_le_survivors_add_lost retained).trans
    (Nat.add_le_add_right retainedCount _)

end Boltzmann.Molecule.RawIncidence
