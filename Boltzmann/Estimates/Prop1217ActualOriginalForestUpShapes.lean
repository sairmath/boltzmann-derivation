module

public import Boltzmann.Estimates.Prop1217ActualFixedForestUpReplay
public import Boltzmann.Estimates.Prop1217ActualRetainedBottomSegment

/-!
# Source-derived first bottom-segment shapes on the original complete tally

Construct UP on the actual retained fixed forest, then decode every step
literally. The retained original bottom segment supplies its native end
and exact atom carrier. Its degree-three lower bound excludes original
Two pieces through the proved degree reader, on this same decoded tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem shape_degree {M : RawIncidence} {S A : Finset M.Atom}
    (shape : M.PieceIsThree S A ∨ M.PieceIsFour S A ∨ M.PieceIsThirtyThreeA S A)
    {a : M.Atom} (member : a ∈ A) : 3 ≤ M.pieceDegree S A a := by
  rcases shape with ⟨n, single, degree⟩ | ⟨n, single, degree⟩ | pair
  · have same : a = n := Finset.mem_singleton.mp (single ▸ member)
    rw [same, degree]
  · have same : a = n := Finset.mem_singleton.mp (single ▸ member)
    rw [same, degree]
    omega
  · obtain ⟨m, n, _different, carrier, _bond, first, second⟩ := pair.1
    have alternatives : a = m ∨ a = n := by simpa only [carrier, Finset.mem_insert, Finset.mem_singleton] using member
    rcases alternatives with rfl | rfl <;> omega

/-- The actual fixed-output UP producer gives an original complete tally
whose first cuts on retained original bottom segments are Three/Four/33A.
All source geometry is checked before execution; no final shape is assumed. -/
theorem q1217_exists_original_forest_up_segment_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.incidence.IsFull) (hbond : data.incidence.BondOrientationWellFormed)
    (S : Finset data.incidence.Atom) (forest : data.incidence.IsForestIn hbond S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S S) :
    ∃ T : data.incidence.proposition1217Tally, T.start = S ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ sa ∈ T.steps, ∀ e : data.incidence.BottomEnd,
        data.incidence.edgeForm e.val ≠ .emptyEnd → data.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ data.incidence.segmentAtoms e.val).Nonempty →
        data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
  let M := data.incidence
  let F := generalCutOutputData data wf Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  have regF := generalCutOutputData_isRegular data wf Sᶜ regular false
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : F.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have imageMember (V : Finset F.incidence.Atom) (a : F.incidence.Atom) : decode a ∈ V.image decode ↔ a ∈ V := by
    constructor
    · rintro member
      obtain ⟨b, inV, same⟩ := Finset.mem_image.mp member
      exact injective same ▸ inV
    · exact fun member => Finset.mem_image.mpr ⟨a, member, rfl⟩
  obtain ⟨steps, fin, nativeT, T, _trace, _terminal, _start, _recorded, _nativeNoB, _nativeNo44,
    start, recorded, _four, noB, no44, budget, shapes, nativeFirst⟩ :=
    q1217_actual_fixed_forest_up_replay data wf regular noTwo hbond S forest sourceNoTop
  refine ⟨T, start, noB, no44, budget, shapes, ?_⟩
  intro sa member e nonempty intact hit
  have currentSubset : sa.1 ⊆ S := by
    have subset := proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
    rwa [start] at subset
  obtain ⟨nativeEnd, free, carrier, nonfixed⟩ := q1217_actual_fixed_retained_bottom_segment
    data wf regular full S e nonempty (fun a onSegment => currentSubset (intact onSegment))
  have originalShape := shapes sa member
  rw [recorded] at member
  obtain ⟨old, oldMember, equal⟩ := List.mem_map.mp member
  subst sa
  have nativeIntact : F.incidence.SegmentIntact old.1 nativeEnd.val := by
    intro a onSegment
    exact (imageMember old.1 a).mp (intact ((carrier a).mp onSegment))
  obtain ⟨a, inCut, onSegment⟩ : ∃ a : F.incidence.Atom,
      a ∈ old.2 ∧ a ∈ F.incidence.segmentAtoms nativeEnd.val := by
    obtain ⟨b, bMember⟩ := hit
    obtain ⟨bInCut, bOnSegment⟩ := Finset.mem_inter.mp bMember
    obtain ⟨a, aInCut, decoded⟩ := Finset.mem_image.mp bInCut
    exact ⟨a, aInCut, (carrier a).mpr (decoded ▸ bOnSegment)⟩
  have firstShape := nativeFirst old oldMember nativeEnd (by rw [free]; intro h; cases h)
    nonfixed nativeIntact ⟨a, Finset.mem_inter.mpr ⟨inCut, onSegment⟩⟩
  have nativeDegree := shape_degree firstShape inCut
  rw [F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF inCut] at nativeDegree
  have survives : decode a ∉ S \ old.1.image decode := by
    intro missing
    exact (Finset.mem_sdiff.mp missing).2
      ((imageMember old.1 a).mpr (nativeT.piece_subset old oldMember inCut))
  have nativeState : (Finset.univ.filter (fun b : F.incidence.Atom => decode b ∉ S \ old.1.image decode)) = old.1 := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected b, true_and, imageMember, not_not]
  have originalState : S \ (S \ old.1.image decode) = old.1.image decode := by
    apply Finset.sdiff_sdiff_eq_self
    intro b bMember
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp bMember
    exact selected c
  have degree := p1218_actual_fixed_degree_sdiff data wf regular S (S \ old.1.image decode) a survives
  rw [nativeState, originalState] at degree
  rw [degree] at nativeDegree
  change 3 ≤ M.degreeIn (old.1.image decode) (decode a) at nativeDegree
  rcases originalShape with ⟨n, single, two⟩ | goodShape
  · change old.2.image decode = {n} at single
    have same : decode a = n := Finset.mem_singleton.mp (single ▸ Finset.mem_image.mpr ⟨a, inCut, rfl⟩)
    have nMember : n ∈ old.2.image decode := single.symm ▸ Finset.mem_singleton_self n
    have twoDegree := two.1
    rw [M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular nMember] at twoDegree
    change M.degreeIn (old.1.image decode) n = 2 at twoDegree
    rw [same] at nativeDegree
    omega
  · exact goodShape

end Boltzmann.HardSphere
