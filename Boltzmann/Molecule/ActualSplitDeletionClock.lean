module

public import Boltzmann.Molecule.ActualPartitionProjectedClockVolume
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph

/-!
# Original block clocks and the actual split-line deletion output

Paper page 93, Proposition 9.8, Part 3, equation (9.99). For ANY retained
atom set, the existing split-line free cut output has precisely the
original parent constraints between retained atoms and the same physical
atom-layer windows. Its strict time domain is the exact image of the
original block domain, not the image of the entire original constrained
molecule domain.

Omitted coordinates are intersected with the retained atoms through their
literal original-atom decoder. The projected domains agree under the
actual retained-coordinate naming equivalence. The existing finite-Pi
reindex theorem proves scalar-one Lebesgue-volume preservation. In the
reverse image proof, only atoms OUTSIDE the retained set receive arbitrary
zero clocks: omitted retained clocks remain the native existential witness.

No single-layer, forest, C-kind, nonempty selection, finite-volume or
source-measure premise is needed. Particle lines, all empty edges and the
original cut construction remain untouched.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSplitDeletionClock

open Classical MeasureTheory Set MoleculeData
open ActualPartitionProjectedClockVolume

noncomputable section

private def selectedEquiv
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom) :
    ↥selected ≃ (data.toyCutOutput hdata selected true).incidence.Atom where
  toFun atom := (data.toyCutOutputAtoms hdata selected true).symm
    ⟨atom.1, decide_eq_true atom.2⟩
  invFun atom := ⟨(data.toyCutOutputAtoms hdata selected true atom).1,
    of_decide_eq_true (data.toyCutOutputAtoms hdata selected true atom).2⟩
  left_inv atom := by
    apply Subtype.ext
    exact congrArg
      (fun named : {a : data.incidence.Atom // decide (a ∈ selected) = true} => named.1)
      ((data.toyCutOutputAtoms hdata selected true).apply_symm_apply
        ⟨atom.1, decide_eq_true atom.2⟩)
  right_inv atom := (data.toyCutOutputAtoms hdata selected true).symm_apply_apply atom

/-- Literal restriction of an original full clock to the actual output's
original retained atom identities. -/
def clockReader
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom)
    (times : Definition73RealAtomTimes data.incidence) :
    Definition73RealAtomTimes (data.toyCutOutput hdata selected true).incidence :=
  fun atom => times (data.toyCutOutputAtoms hdata selected true atom).1

/-- Native strict clock constraints are exactly the original constraints
internal to the selected block, with unchanged physical layer windows. -/
theorem clockReader_mem_iff
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom) (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes data.incidence) :
    clockReader data hdata selected times ∈
        definition73RealAssociatedTimeDomain
          (data.toyCutOutput hdata selected true).layers tau ↔
      times ∈ blockClockDomain data.layers tau selected := by
  let e := selectedEquiv data hdata selected
  have layerRead (atom : (data.toyCutOutput hdata selected true).incidence.Atom) :
      (data.toyCutOutput hdata selected true).layers.atomLayer atom =
        data.layers.atomLayer (e.symm atom).1 :=
    data.toyCutOutput_atomLayer hdata selected true atom
  constructor
  · intro member
    refine ⟨?_, ?_⟩
    · intro atom inside
      have window := member.1 (e ⟨atom, inside⟩)
      rw [layerRead] at window
      change (((data.layers.atomLayer (e.symm (e ⟨atom, inside⟩)).1).1 : ℝ) - 1) *
          (tau.1 : ℝ) < times (e.symm (e ⟨atom, inside⟩)).1 ∧
        times (e.symm (e ⟨atom, inside⟩)).1 <
          ((data.layers.atomLayer (e.symm (e ⟨atom, inside⟩)).1).1 : ℝ) *
            (tau.1 : ℝ) at window
      simpa only [Equiv.symm_apply_apply] using window
    · intro parent parentMember child childMember relation
      have native : (data.toyCutOutput hdata selected true).incidence.Parent
          (e ⟨parent, parentMember⟩) (e ⟨child, childMember⟩) := by
        apply (data.toyCutOutput_parent hdata selected true _ _).mpr
        change data.incidence.Parent
          (e.symm (e ⟨parent, parentMember⟩)).1
          (e.symm (e ⟨child, childMember⟩)).1
        simpa only [Equiv.symm_apply_apply] using relation
      have order := member.2 _ _ native
      change times (e.symm (e ⟨child, childMember⟩)).1 <
        times (e.symm (e ⟨parent, parentMember⟩)).1 at order
      simpa only [Equiv.symm_apply_apply] using order
  · intro member
    refine ⟨?_, ?_⟩
    · intro atom
      rw [layerRead]
      exact member.1 (e.symm atom).1 (e.symm atom).2
    · intro parent child relation
      exact member.2 (e.symm parent).1 (e.symm parent).2
        (e.symm child).1 (e.symm child).2
        ((data.toyCutOutput_parent hdata selected true parent child).mp relation)

private def extendClock
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom)
    (times : Definition73RealAtomTimes (data.toyCutOutput hdata selected true).incidence) :
    Definition73RealAtomTimes data.incidence :=
  fun atom => if inside : atom ∈ selected then
    times (selectedEquiv data hdata selected ⟨atom, inside⟩) else 0

private theorem extendClock_apply
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom)
    (times : Definition73RealAtomTimes (data.toyCutOutput hdata selected true).incidence)
    (atom : ↥selected) :
    extendClock data hdata selected times atom.1 =
      times (selectedEquiv data hdata selected atom) := by
  simp only [extendClock, dite_eq_left atom.2]

private theorem clockReader_extendClock
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom)
    (times : Definition73RealAtomTimes (data.toyCutOutput hdata selected true).incidence) :
    clockReader data hdata selected (extendClock data hdata selected times) = times := by
  let e := selectedEquiv data hdata selected
  funext atom
  change extendClock data hdata selected times (e.symm atom).1 = times atom
  rw [extendClock_apply]
  exact congrArg times (e.apply_symm_apply atom)

/-- Exact full-domain image: extension outside the selected block supplies
the reverse witness without fixing any omitted retained clock. -/
theorem clockReader_image_blockClockDomain
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom) (tau : PositiveLayerWidth) :
    clockReader data hdata selected '' blockClockDomain data.layers tau selected =
      definition73RealAssociatedTimeDomain
        (data.toyCutOutput hdata selected true).layers tau := by
  ext times
  constructor
  · rintro ⟨original, member, rfl⟩
    exact (clockReader_mem_iff data hdata selected tau original).mpr member
  · intro member
    refine ⟨extendClock data hdata selected times, ?_,
      clockReader_extendClock data hdata selected times⟩
    apply (clockReader_mem_iff data hdata selected tau _).mp
    rw [clockReader_extendClock]
    exact member

/-- Exactly the omitted ORIGINAL labels that belong to the retained output. -/
def nativeOmitted
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected omitted : Finset data.incidence.Atom) :
    Finset (data.toyCutOutput hdata selected true).incidence.Atom :=
  Finset.univ.filter fun atom =>
    (data.toyCutOutputAtoms hdata selected true atom).1 ∈ omitted

private def retainedNaming
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected omitted : Finset data.incidence.Atom) :
    ↥(selected \ omitted) ≃
      ↥((Finset.univ : Finset (data.toyCutOutput hdata selected true).incidence.Atom) \
        nativeOmitted data hdata selected omitted) where
  toFun atom :=
    ⟨selectedEquiv data hdata selected ⟨atom.1, (Finset.mem_sdiff.mp atom.2).1⟩, by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro member
      have omittedMember := (Finset.mem_filter.mp member).2
      change ((data.toyCutOutputAtoms hdata selected true)
        ((data.toyCutOutputAtoms hdata selected true).symm
          ⟨atom.1, decide_eq_true (Finset.mem_sdiff.mp atom.2).1⟩)).1 ∈ omitted
        at omittedMember
      rw [Equiv.apply_symm_apply] at omittedMember
      exact (Finset.mem_sdiff.mp atom.2).2 omittedMember⟩
  invFun atom :=
    ⟨(data.toyCutOutputAtoms hdata selected true atom.1).1, by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact of_decide_eq_true (data.toyCutOutputAtoms hdata selected true atom.1).2
      · simpa only [nativeOmitted, Finset.mem_filter, Finset.mem_univ, true_and] using
          (Finset.mem_sdiff.mp atom.2).2⟩
  left_inv atom := by
    apply Subtype.ext
    exact congrArg
      (fun named : {a : data.incidence.Atom // decide (a ∈ selected) = true} => named.1)
      ((data.toyCutOutputAtoms hdata selected true).apply_symm_apply
        ⟨atom.1, decide_eq_true (Finset.mem_sdiff.mp atom.2).1⟩)
  right_inv atom := by
    apply Subtype.ext
    exact (data.toyCutOutputAtoms hdata selected true).symm_apply_apply atom.1

/-- Native retained clocks reindexed to their exact original retained labels. -/
def projectedClockChart
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected omitted : Finset data.incidence.Atom) :
    (↥((Finset.univ : Finset (data.toyCutOutput hdata selected true).incidence.Atom) \
      nativeOmitted data hdata selected omitted) → ℝ) ≃ᵐ (↥(selected \ omitted) → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
    (retainedNaming data hdata selected omitted)).symm

/-- The finite-coordinate chart has exactly unit Lebesgue Jacobian. -/
theorem measurePreserving_projectedClockChart
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected omitted : Finset data.incidence.Atom) :
    MeasurePreserving (projectedClockChart data hdata selected omitted) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ)
    (retainedNaming data hdata selected omitted)).symm

/-- Literal projected image correspondence, including empty retained or
omitted carriers and arbitrary original physical layer windows. -/
theorem projectedClockChart_preimage
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected omitted : Finset data.incidence.Atom) (tau : PositiveLayerWidth) :
    projectedClockChart data hdata selected omitted ⁻¹'
        projectedBlockClockDomain data.layers tau selected omitted =
      ActualProjectedClockDomain.projectedDomain
        (data.toyCutOutput hdata selected true).layers tau
        (nativeOmitted data hdata selected omitted) := by
  let f := retainedNaming data hdata selected omitted
  let chart := projectedClockChart data hdata selected omitted
  have chartApply
      (times : ↥((Finset.univ : Finset
        (data.toyCutOutput hdata selected true).incidence.Atom) \
          nativeOmitted data hdata selected omitted) → ℝ)
      (atom : ↥(selected \ omitted)) :
      chart times atom = times (f atom) := rfl
  ext retained
  constructor
  · rintro ⟨times, member, equal⟩
    refine ⟨clockReader data hdata selected times,
      (clockReader_mem_iff data hdata selected tau times).mpr member, ?_⟩
    funext atom
    have read := congrFun equal (f.symm atom)
    rw [chartApply, f.apply_symm_apply] at read
    exact read
  · rintro ⟨times, member, equal⟩
    refine ⟨extendClock data hdata selected times, ?_, ?_⟩
    · apply (clockReader_mem_iff data hdata selected tau _).mp
      rw [clockReader_extendClock]
      exact member
    · funext atom
      change extendClock data hdata selected times atom.1 = chart retained atom
      rw [extendClock_apply data hdata selected times
        ⟨atom.1, (Finset.mem_sdiff.mp atom.2).1⟩, chartApply]
      exact congrFun equal (f atom)

/-- Exact volume equality between the original retained-block projection
and the actual split-output projection; no independent-clock law is used. -/
theorem volume_projectedBlockClockDomain_eq_native
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected omitted : Finset data.incidence.Atom) (tau : PositiveLayerWidth) :
    volume (projectedBlockClockDomain data.layers tau selected omitted) =
      volume (ActualProjectedClockDomain.projectedDomain
        (data.toyCutOutput hdata selected true).layers tau
        (nativeOmitted data hdata selected omitted)) := by
  rw [← projectedClockChart_preimage data hdata selected omitted tau]
  exact ((measurePreserving_projectedClockChart data hdata selected omitted).measure_preimage
    (isOpen_projectedBlockClockDomain data.layers tau selected omitted).measurableSet.nullMeasurableSet).symm

/-- The number of omitted native clocks is exactly the original intersection
cardinality, not the size of the full original omitted set. -/
theorem nativeOmitted_card
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected omitted : Finset data.incidence.Atom) :
    (nativeOmitted data hdata selected omitted).card = (selected ∩ omitted).card := by
  let e := selectedEquiv data hdata selected
  symm
  apply Finset.card_bij
    (fun original member => e ⟨original, (Finset.mem_inter.mp member).1⟩)
  · intro original member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (data.toyCutOutputAtoms hdata selected true
      ((data.toyCutOutputAtoms hdata selected true).symm ⟨original, _⟩)).1 ∈ omitted
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_inter.mp member).2
  · intro first firstMember second secondMember equal
    exact congrArg Subtype.val (e.injective equal)
  · intro named member
    refine ⟨(e.symm named).1, Finset.mem_inter.mpr ⟨(e.symm named).2, ?_⟩,
      e.apply_symm_apply named⟩
    exact (Finset.mem_filter.mp member).2

end

end Boltzmann.Molecule.ActualSplitDeletionClock
