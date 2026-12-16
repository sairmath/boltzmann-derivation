module

public import Boltzmann.HardSphere.Section5RetainedComplementSplit
public import Boltzmann.HardSphere.Section5ActualRetainedFiberOperators
public import Boltzmann.Molecule.Cutting.ToyPathDisjointRoots

/-!
# Read genuine full paper-root splits in the original actual pair carrier

The existing quotient equivalence returns the very same physical retained
and discarded restrictions. The root bookkeeping below uses the existing
generic native-union root readers, without introducing another marking sum.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

/-- Original root labels in the native disjoint union are exactly the two
original root-label sets. The line/root readers are the existing ones. -/
theorem labeledDisjointUnion_rootLabelSet (left right : LabeledMolecule)
    (bounds : left.data.layers.bounds = right.data.layers.bounds)
    (disjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    (LabeledMolecule.disjointUnion left right bounds disjoint).labels.rootLabelSet
        (LabeledMolecule.disjointUnion left right bounds disjoint).data.layers =
      left.labels.rootLabelSet left.data.layers ∪ right.labels.rootLabelSet right.data.layers := by
  let union := LabeledMolecule.disjointUnion left right bounds disjoint
  ext label
  rw [Finset.mem_union, LineLabeling.mem_rootLabelSet, LineLabeling.mem_rootLabelSet,
    LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, root, labelEq⟩
    refine (RawIncidence.disjointUnion_line_cases left.data.incidence right.data.incidence
      (fun line => union.data.layers.IsRootLine line → union.labels line = label →
        (∃ line, left.data.layers.IsRootLine line ∧ left.labels line = label) ∨
        (∃ line, right.data.layers.IsRootLine line ∧ right.labels line = label)) ?_ ?_ line) root labelEq
    · intro line root labelEq
      exact Or.inl ⟨line, (toy_disjointUnion_isRootLine_inl_iff left right bounds disjoint line).mp root,
        (LabeledMolecule.disjointUnion_label_inl left right bounds disjoint line).symm.trans labelEq⟩
    · intro line root labelEq
      exact Or.inr ⟨line, (toy_disjointUnion_isRootLine_inr_iff left right bounds disjoint line).mp root,
        (LabeledMolecule.disjointUnion_label_inr left right bounds disjoint line).symm.trans labelEq⟩
  · rintro (⟨line, root, labelEq⟩ | ⟨line, root, labelEq⟩)
    · exact ⟨RawIncidence.inlLine left.data.incidence right.data.incidence line,
        (toy_disjointUnion_isRootLine_inl_iff left right bounds disjoint line).mpr root,
        (LabeledMolecule.disjointUnion_label_inl left right bounds disjoint line).trans labelEq⟩
    · exact ⟨RawIncidence.inrLine left.data.incidence right.data.incidence line,
        (toy_disjointUnion_isRootLine_inr_iff left right bounds disjoint line).mpr root,
        (LabeledMolecule.disjointUnion_label_inr left right bounds disjoint line).trans labelEq⟩

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)

/-- A full actual split with the paper's root marking is represented by an
actual pair, with both of its canonical physical restrictions unchanged. -/
theorem exists_actualPair_of_full_paperRoot_split
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (full : split.source.2.2.1.data.IsFull)
    (roots : split.source.2.2.1.labels.rootLabelSet split.source.2.2.1.data.layers = Finset.Icc 1 s) :
    ∃ pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
      Nonempty (PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule
        (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule) ∧
      Nonempty (PhysicalLabeledMoleculeIso (discardedCanonicalOneLayer split).molecule
        (discardedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule) := by
  let original : {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
      physicalCreatedClassIsFull cls ∧ Definition510Equation525PhysicalCreatedClassHasPaperRoots cls} :=
    ⟨definition510Equation526PhysicalSplitCreatedProjection split, full, roots⟩
  let pair := fullCreatedPaperPairEquiv two original
  have same := actualRealizedPairSplit_createdProjection two pair
  change definition510Equation526PhysicalSplitCreatedProjection (actualRealizedPairSplit two pair) =
    ((fullCreatedPaperPairEquiv two).symm ((fullCreatedPaperPairEquiv two) original)).1 at same
  rw [Equiv.symm_apply_apply] at same
  obtain ⟨iso⟩ := (definition510Equation525PhysicalCreatedClass_eq_iff
    (definition510Equation525PhysicalForget split.source)
    (definition510Equation525PhysicalForget (actualRealizedPairSplit two pair).source)).mp same.symm
  refine ⟨pair, ⟨?_⟩, ⟨?_⟩⟩
  · exact iso.canonicalComponentRestrictionPhysicalIsoOfMapEq _ _
      (split.trace.targetRetainedComponents_map_eq (actualRealizedPairSplit two pair).trace
        s_le_N s_le_N iso)
  · exact iso.canonicalComponentRestrictionPhysicalIsoOfMapEq _ _
      (split.trace.targetDiscardedComponents_map_eq (actualRealizedPairSplit two pair).trace
        s_le_N s_le_N iso)

/-- Complete physical equality of the actual retained molecules gives
precisely equality of their original printed retained coordinates. -/
theorem actualPairRetainedClass_eq_of_physical
    (first second : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (iso : PhysicalLabeledMoleculeIso
      (retainedCanonicalOneLayer (actualRealizedPairSplit two first)).molecule
      (retainedCanonicalOneLayer (actualRealizedPairSplit two second)).molecule) :
    actualPairRetainedClass two first = actualPairRetainedClass two second := by
  unfold actualPairRetainedClass
  rw [← actualRealizedPairSplit_pairProjection two first, ← actualRealizedPairSplit_pairProjection two second]
  apply Quotient.sound
  exact ⟨(actualRealizedPairRetainedPhysicalIso two first).symm.trans
    (iso.trans (actualRealizedPairRetainedPhysicalIso two second))⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
