module

public import Boltzmann.Estimates.Prop97ActualRecLargeThinMarkedSource
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpper
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry

/-!
# Directions on the same selected literal complement

The marked set is a union of components only within the selected thin band.
Its untouched complement therefore uses two directions: the part below the
original bottom goes DOWN, while the remaining part goes UP in the current
complement state. The original full molecule and the actual thin parent order
produce these entry conditions. No fixed-end condition on the whole complement
is assumed.

The auxiliary UD object below records a partition of the original atoms. It
does not assert a forest or select another execution. The existing lower-cut
lemma handles intact serial O paths between its parts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The original selected marked union produces the directed entry conditions
for its literal complement, with no additional output qualification premise. -/
theorem c12_recLarge_same_selected_owner_complement_directions
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (L Gamma : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one L Gamma K indices)
    (plus : ThinLayer N.data.layers.bounds) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot plus
    let Y := N.data.incidence.p1211MarkedUnion A X
    let S : Finset N.data.incidence.Atom := Finset.univ \ Y
    let D := R.atomsThinIio bot
    let U := S \ D
    D ⊆ S ∧ U ⊆ S ∧ S = U ∪ D ∧ Disjoint U D ∧ S \ U = D ∧
      N.data.incidence.NoCTopFixedEndIn S U ∧
      N.data.incidence.NoCBottomFixedEndIn (S \ U) (S \ U) := by
  classical
  intro R bot X A Y S D U
  let M := N.data.incidence
  have empty : R.deleted = ∅ := actual.empty
  have ordered : ∀ a b : M.Atom, M.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a) := actual.ordered
  have markedSubset : Y ⊆ A := M.p1211_markedUnion_subset A X
  have downInside : D ⊆ S := by
    intro a member
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro marked
    have low := ((R.mem_atomsThinIio bot a).mp member).2
    have high := ((R.mem_atomsThinIcc bot plus a).mp (markedSubset marked)).2.1
    exact ((ThinLayer.not_lt_iff_le (R.thinLayer a) bot).mpr high) low
  have upInside : U ⊆ S := Finset.sdiff_subset
  have partition : S = U ∪ D := by
    ext a
    change a ∈ S ↔ a ∈ S \ D ∪ D
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro member
      by_cases down : a ∈ D
      · exact Or.inr down
      · exact Or.inl ⟨member, down⟩
    · rintro (⟨member, _⟩ | down)
      · exact member
      · exact downInside down
  have apart : Disjoint U D := by
    apply Finset.disjoint_left.mpr
    intro a upper lower
    exact (Finset.mem_sdiff.mp upper).2 lower
  have remaining : S \ U = D := by
    ext a
    change a ∈ S \ (S \ D) ↔ a ∈ D
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨member, absent⟩
      by_contra notDown
      exact absent ⟨member, notDown⟩
    · intro down
      exact ⟨downInside down, fun member => member.2 down⟩
  let W : M.proposition1217UD := {
    state := Finset.univ
    upper := U
    lower := Y ∪ D
    union_eq := by
      ext a
      by_cases marked : a ∈ Y <;> by_cases down : a ∈ D <;>
        simp [U, S, marked, down]
    disjoint_parts := by
      apply Finset.disjoint_left.mpr
      intro a upper lower
      rcases Finset.mem_union.mp lower with marked | down
      · exact (Finset.mem_sdiff.mp (upInside upper)).2 marked
      · exact (Finset.mem_sdiff.mp upper).2 down }
  have noReverse : ∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ M.Parent a b := by
    intro a lower b upper parent
    change a ∈ Y ∪ D at lower
    change b ∈ U at upper
    have bState : b ∈ S := upInside upper
    have bNotDown : b ∉ D := (Finset.mem_sdiff.mp upper).2
    have bLower : bot.Le (R.thinLayer b) := by
      apply (ThinLayer.not_lt_iff_le (R.thinLayer b) bot).mp
      intro below
      exact bNotDown ((R.mem_atomsThinIio bot b).mpr ⟨by simp [empty], below⟩)
    have parentOrder := ordered a b parent
    rcases Finset.mem_union.mp lower with marked | down
    · have aUpper := ((R.mem_atomsThinIcc bot plus a).mp (markedSubset marked)).2.2
      have bBand : b ∈ A :=
        (R.mem_atomsThinIcc bot plus b).mpr
          ⟨by simp [empty], bLower, ThinLayer.le_trans parentOrder aUpper⟩
      have bMarked : b ∈ Y := M.p1211_markedUnion_closed A X
        a marked b bBand (Or.inl parent)
      exact (Finset.mem_sdiff.mp bState).2 bMarked
    · have aBelow := ((R.mem_atomsThinIio bot a).mp down).2
      exact bNotDown ((R.mem_atomsThinIio bot b).mpr
        ⟨by simp [empty], ThinLayer.lt_of_le_of_lt parentOrder aBelow⟩)
  have originalNoTop : M.NoCTopFixedEndIn W.state W.upper := by
    intro p _member _kind _side
    change M.portForm Finset.univ p ≠ .nonemptyEnd .fixed
    rw [M.portForm_univ]
    exact M.isFull_iff_no_fixedEnd.mp actual.full _
  have markedLower : Y ⊆ W.lower := Finset.subset_union_left
  have noTop : M.NoCTopFixedEndIn S U := by
    simpa only [W, S] using p1218_noTop_after_lower_cut
      N.wellFormed.linePathWellFormed noReverse originalNoTop markedLower
  obtain ⟨_, _, _, lowerRemainder⟩ := q1215_actual_thin_band_partition
    M R empty bot bot (ThinLayer.le_refl bot)
  have noBottomWindow := (q1215_actual_thin_band_no_fixed_sides M R
    N.wellFormed.linePathWellFormed actual.full empty ordered
    bot bot (ThinLayer.le_refl bot)).2
  have noBottom : M.NoCBottomFixedEndIn D D := by
    simpa only [lowerRemainder] using noBottomWindow
  refine ⟨downInside, upInside, partition, apart, remaining, noTop, ?_⟩
  rw [remaining]
  exact noBottom

end Boltzmann.HardSphere.Proposition97Qualified
