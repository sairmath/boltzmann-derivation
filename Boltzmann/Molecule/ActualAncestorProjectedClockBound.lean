module

public import Boltzmann.Molecule.ActualAncestorClockVolume
public import Boltzmann.Molecule.ActualProjectedClockBound

/-!
# The original ancestor projected clock bound

Locked arXiv:2408.07818v3, printed92, the time-reversed version of(9.91).
The projected set below is the literal restriction IMAGE of the native
original ancestor clock domain. Original parent inequalities, atom labels,
interval endpoints and all omitted ancestor coordinates are retained in
the witness; none of the omitted clocks is fixed to define the image.

Reflection t ↦ a+b-t and a membership-proof-only retained-coordinate
reindexing preserve native finite Pi Lebesgue volume with scalar one.
Their preimage of the reversed-incidence projected domain is proved to
be exactly the original projected ancestor domain. In the native-to-full
direction, extension changes only coordinates OUTSIDE the ancestor set,
which do not occur in the domain constraints. No extension law or measure
identity is assumed.

The proved descendant projected bound then gives exactly the original
ancestor denominator and factorial ratio, including empty retained
carriers and equal endpoints. This is not a forest decomposition, source
law, physical Delta assertion or complete Proposition9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAncestorProjectedClockBound

open Classical MeasureTheory Set
open ActualClockOrientationReversal
open scoped BigOperators ENNReal

noncomputable section

/-- Literal restriction image of the ORIGINAL native ancestor clock
domain, with no assigned values for the omitted ancestor coordinates. -/
def projectedAncestorClockDomain
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) :
    Set (↥(M.ancestorsOf root \ omitted) → ℝ) :=
  Finset.restrict₂ (π := fun _ : M.Atom => ℝ)
      (show M.ancestorsOf root \ omitted ⊆ M.ancestorsOf root from Finset.sdiff_subset) ''
    ActualAncestorClockVolume.ancestorClockDomain M root a b

/-- Exact time-reversed projected bound(9.91) on original ancestor
coordinates, with the original ancestor-count denominator and factorials. -/
theorem volume_projectedAncestorClockDomain_le_ancestor_factorial_quotient
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) (hab : a ≤ b) :
    volume (projectedAncestorClockDomain M root omitted a b) ≤
      ENNReal.ofReal
        ((b - a) ^ ((M.ancestorsOf root).card - (M.ancestorsOf root ∩ omitted).card) /
          (∏ atom ∈ M.ancestorsOf root, ((M.ancestorsOf atom).card : ℝ)) *
          ((M.ancestorsOf root).card.factorial : ℝ) /
          (((M.ancestorsOf root).card - (M.ancestorsOf root ∩ omitted).card).factorial : ℝ)) := by
  classical
  have sameAncestor (atom : M.Atom) :
      atom ∈ M.toyReverse.descendantsOf root ↔ atom ∈ M.ancestorsOf root := by
    rw [descendantsOf_toyReverse_eq_ancestorsOf]
  have sameRetained (atom : M.Atom) :
      atom ∈ M.toyReverse.descendantsOf root \ omitted ↔
        atom ∈ M.ancestorsOf root \ omitted := by
    rw [descendantsOf_toyReverse_eq_ancestorsOf]
  let atomEquiv : ↥(M.toyReverse.descendantsOf root \ omitted) ≃
      ↥(M.ancestorsOf root \ omitted) := Equiv.subtypeEquivRight sameRetained
  let reindex : (↥(M.ancestorsOf root \ omitted) → ℝ) ≃ᵐ
      (↥(M.toyReverse.descendantsOf root \ omitted) → ℝ) :=
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥(M.ancestorsOf root \ omitted) => ℝ) atomEquiv).symm
  let reflection : (↥(M.ancestorsOf root \ omitted) → ℝ) →
      (↥(M.ancestorsOf root \ omitted) → ℝ) :=
    fun retained atom => a + b - retained atom
  let chart : (↥(M.ancestorsOf root \ omitted) → ℝ) →
      (↥(M.toyReverse.descendantsOf root \ omitted) → ℝ) :=
    fun retained => reindex (reflection retained)
  have chartApply (retained : ↥(M.ancestorsOf root \ omitted) → ℝ)
      (atom : ↥(M.toyReverse.descendantsOf root \ omitted)) :
      chart retained atom = a + b - retained (atomEquiv atom) := rfl
  have reindexPreserving : MeasurePreserving reindex volume volume :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : ↥(M.ancestorsOf root \ omitted) => ℝ) atomEquiv).symm
  have reflectionPreserving : MeasurePreserving reflection volume volume := by
    exact volume_preserving_pi fun _ : ↥(M.ancestorsOf root \ omitted) =>
      Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)
  have chartPreserving : MeasurePreserving chart volume volume :=
    reindexPreserving.comp reflectionPreserving
  have preimage :
      chart ⁻¹' ActualProjectedRootClockSections.projectedRootDomain
          M.toyReverse root omitted a b =
        projectedAncestorClockDomain M root omitted a b := by
    ext retained
    constructor
    · rintro ⟨reversedTimes, member, equal⟩
      let native : (atom : M.ancestorsOf root) → ℝ :=
        fun atom => a + b - reversedTimes atom.1
      refine ⟨native, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro atom
          have bounds := member.1 atom.1 ((sameAncestor atom.1).mpr atom.2)
          change a < a + b - reversedTimes atom.1 ∧
            a + b - reversedTimes atom.1 < b
          constructor <;> linarith [bounds.1, bounds.2]
        · intro parent child related
          have reversed : M.toyReverse.Parent child.1 parent.1 :=
            (M.toyReverse_parent child.1 parent.1).mpr related
          have order := member.2 child.1 ((sameAncestor child.1).mpr child.2)
            parent.1 ((sameAncestor parent.1).mpr parent.2) reversed
          change a + b - reversedTimes child.1 < a + b - reversedTimes parent.1
          linarith
      · funext atom
        have read := congrFun equal (atomEquiv.symm atom)
        change reversedTimes (atomEquiv.symm atom).1 =
          chart retained (atomEquiv.symm atom) at read
        simp only [chartApply, Equiv.apply_symm_apply] at read
        change a + b - reversedTimes atom.1 = retained atom
        change reversedTimes atom.1 = a + b - retained atom at read
        linarith
    · rintro ⟨native, member, equal⟩
      let extended : Definition73RealAtomTimes M :=
        Function.updateFinset (fun _ => 0) (M.ancestorsOf root) native
      have extensionRead (atom : M.Atom) (ancestor : atom ∈ M.ancestorsOf root) :
          extended atom = native ⟨atom, ancestor⟩ := by
        simp only [extended, Function.updateFinset, ancestor, dite_true]
      let reversedTimes : Definition73RealAtomTimes M.toyReverse :=
        fun atom => a + b - extended atom
      refine ⟨reversedTimes, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro atom descendant
          have ancestor := (sameAncestor atom).mp descendant
          have bounds := member.1 ⟨atom, ancestor⟩
          change a < a + b - extended atom ∧ a + b - extended atom < b
          rw [extensionRead atom ancestor]
          constructor <;> linarith [bounds.1, bounds.2]
        · intro parent parentMember child childMember related
          have parentAncestor := (sameAncestor parent).mp parentMember
          have childAncestor := (sameAncestor child).mp childMember
          have original : M.Parent child parent :=
            (M.toyReverse_parent parent child).mp related
          have order := member.2 ⟨child, childAncestor⟩ ⟨parent, parentAncestor⟩ original
          change a + b - extended child < a + b - extended parent
          rw [extensionRead child childAncestor, extensionRead parent parentAncestor]
          linarith
      · funext atom
        have ancestor := (sameAncestor atom.1).mp (Finset.mem_sdiff.mp atom.2).1
        have read := congrFun equal (atomEquiv atom)
        change native ⟨atom.1, ancestor⟩ = retained (atomEquiv atom) at read
        change a + b - extended atom.1 = chart retained atom
        rw [chartApply, extensionRead atom.1 ancestor, read]
  calc
    volume (projectedAncestorClockDomain M root omitted a b) =
        volume (ActualProjectedRootClockSections.projectedRootDomain
          M.toyReverse root omitted a b) := by
      rw [← preimage]
      exact chartPreserving.measure_preimage
        (ActualProjectedRootClockSections.measurableSet_projectedRootDomain
          M.toyReverse root omitted a b).nullMeasurableSet
    _ ≤ ENNReal.ofReal
        ((b - a) ^ ((M.toyReverse.descendantsOf root).card -
            (M.toyReverse.descendantsOf root ∩ omitted).card) /
          (∏ atom ∈ M.toyReverse.descendantsOf root,
            ((M.toyReverse.descendantsOf atom).card : ℝ)) *
          ((M.toyReverse.descendantsOf root).card.factorial : ℝ) /
          (((M.toyReverse.descendantsOf root).card -
            (M.toyReverse.descendantsOf root ∩ omitted).card).factorial : ℝ)) :=
      ActualProjectedClockBound.volume_projectedRootDomain_le_descendant_factorial_quotient
        M.toyReverse (M.toyReverse_parentAcyclic acyclic)
        (oneParent_toyReverse_of_oneChild M oneChild) root omitted a b hab
    _ = _ := by simp only [descendantsOf_toyReverse_eq_ancestorsOf]

end

end Boltzmann.Molecule.ActualAncestorProjectedClockBound
