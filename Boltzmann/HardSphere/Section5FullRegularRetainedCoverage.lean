module

public import Boltzmann.HardSphere.Section5RegularPairRealization
public import Boltzmann.HardSphere.Section5EmptyCComplement
public import Boltzmann.HardSphere.Section5ActualRetainedImage

/-!
# Every full regular retained class belongs to the actual image

An arbitrary printed regular molecule is paired with the existing empty
collision word on its missing physical labels. The original selected
creation and split then recover the molecule. Thus coverage of the full
regular outer domain is proved, rather than assumed as an image condition.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)

/-- Every full regular paper molecule is an actual retained coordinate,
with all physical labels, root marks and incidence recovered. -/
theorem exists_actualPair_of_full_regular
    (left : Definition57OneLayerMolecule ell)
    (regular : Definition57ExactIsFRepresentative parameters ell s left.molecule)
    (full : left.molecule.data.IsFull)
    (noLinks : left.molecule.data.incidence.linkCount = 0)
    (labels : left.molecule.labels.labelSet ⊆ Finset.Icc 1 N) :
    ∃ pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
      Nonempty (PhysicalLabeledMoleculeIso left.molecule
        (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule) := by
  let right := emptyCComplement left.layer_positive (Finset.Icc 1 N \ left.molecule.labels.labelSet)
  obtain ⟨rightLabels, rightC, rightFull, rightNoLinks, rightRoots, rightBounds⟩ :=
    emptyCComplement_conditions left.layer_positive (Finset.Icc 1 N \ left.molecule.labels.labelSet) parameters two
  obtain ⟨pair, retainedIso, _⟩ := exists_actualPair_of_regular_complement s_le_N two left right
    regular full noLinks labels rightLabels rightC rightFull rightNoLinks rightRoots rightBounds
  exact ⟨pair, retainedIso⟩

/-- Fullness is invariant under the original all-label-preserving retained quotient. -/
def retainedClassIsFull
    (retained : Definition510Equation517PhysicalRetainedClass N ell s parameters) : Prop :=
  Quotient.liftOn retained (fun M => M.1.data.IsFull) (by
    intro first second equivalent
    obtain ⟨iso⟩ := equivalent
    exact propext iso.dataIso.isFull_iff.symm)

/-- Each actually retained class has free and empty ends. -/
theorem actualPairRetainedClass_isFull
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    retainedClassIsFull (actualPairRetainedClass two pair) := by
  unfold actualPairRetainedClass
  rw [← actualRealizedPairSplit_pairProjection two pair]
  exact (actualRealizedPairRetainedPhysicalIso two pair).dataIso.isFull_iff.mpr
    (actualRetained_isFull two pair)

/-- The broad full regular printed carrier is covered by the actual image. -/
theorem full_regular_retainedClass_mem_actualImage
    (retained : Definition510Equation517PhysicalRetainedClass N ell s parameters)
    (regular : Definition510Equation517PhysicalRetainedClassIsRegular retained)
    (full : retainedClassIsFull retained) :
    retained ∈ ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two := by
  induction retained using Quotient.inductionOn with
  | h retained =>
    change Definition57PhysicalExactIsFRepresentative parameters ell s retained.1 at regular
    change retained.1.data.IsFull at full
    let left : Definition57OneLayerMolecule ell :=
      ⟨retained.1, regular.1.1.1, regular.1.1.2.1.1, regular.1.1.2.1.2⟩
    obtain ⟨pair, ⟨iso⟩⟩ := exists_actualPair_of_full_regular (s_le_N := s_le_N) two left
      regular.1 full regular.2 retained.2.2
    refine ⟨pair, ?_⟩
    unfold actualPairRetainedClass
    rw [← actualRealizedPairSplit_pairProjection two pair]
    apply Quotient.sound
    exact ⟨(actualRealizedPairRetainedPhysicalIso two pair).symm.trans iso.symm⟩

/-- On the original regular retained carrier, actual-image membership is
exactly fullness; no selected-creation hypothesis remains. -/
theorem regular_retainedClass_mem_actualImage_iff_full
    (retained : Definition510Equation517PhysicalRetainedClass N ell s parameters)
    (regular : Definition510Equation517PhysicalRetainedClassIsRegular retained) :
    retained ∈ ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two ↔
      retainedClassIsFull retained := by
  constructor
  · rintro ⟨pair, rfl⟩
    exact actualPairRetainedClass_isFull two pair
  · exact full_regular_retainedClass_mem_actualImage two retained regular

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
