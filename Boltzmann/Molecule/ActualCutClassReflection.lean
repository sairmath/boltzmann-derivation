module

public import Boltzmann.Molecule.Definition812GeneralCutPhaseReader
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors

/-!
# Original class of every actual cut coordinate

For the terminal native-operator identification used after P8.18 in (9.64),
read every actual cut edge back to its SAME original maximal O-class. This
includes affected classes and all newly fixed copies; the statement does not
require the original class to be unaffected. A cut may split a class, so no
bijection of parent and child maximal-class sets is asserted.

The reader is combinatorial and chosen before any phase assignment. Its
phase evaluation is exactly the existing actual generalCutPhaseReader.
This supplies label compatibility for deeper anchor propagation, not a
measure identity, arbitrary conditional kernel, or complete P8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutClassReflection

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors

noncomputable section

variable {M : RawIncidence} (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic)
  (selection : Finset M.Atom)

/-- The original class of a named replacement is its actual source block. -/
def carrierClass : GeneralCutEdgeCarrier hp ha selection → M.MaximalOvSegment
  | .inl edge => M.maximalOvSegmentOf edge.val
  | .inr block => block.1.val

def originalClass (edge : (generalCutIncidence hp ha selection).Edge) :
    M.MaximalOvSegment :=
  carrierClass hp ha selection ((generalCutEdgeNaming hp ha selection).symm edge)

theorem originalClass_named (edge : GeneralCutEdgeCarrier hp ha selection) :
    originalClass hp ha selection (generalCutEdgeNaming hp ha selection edge) =
      carrierClass hp ha selection edge := by
  unfold originalClass
  rw [Equiv.symm_apply_apply]

/-- Both original and replaced ports keep their actual original class. -/
theorem originalClass_port (port : M.Port) :
    originalClass hp ha selection
        ((generalCutIncidence hp ha selection).portEdge port) =
      M.maximalOvSegmentOf (M.portEdge port) := by
  obtain ⟨entry, rfl⟩ := (affectedSegmentPortEquiv hp selection).symm.surjective port
  rcases entry with untouched | block
  · change originalClass hp ha selection
      ((generalCutRaw hp ha selection).portEdge untouched.val) = _
    rw [generalCutRaw_portEdge_untouched hp ha selection untouched.val untouched.property,
      originalClass_named]
    rfl
  · change originalClass hp ha selection
      ((generalCutRaw hp ha selection).portEdge block.2.val) = _
    rw [generalCutRaw_portEdge_affected hp ha selection block, originalClass_named]
    exact (original_class_of_canonical_bond_port hp block.1.val block.2).symm

private theorem serial_ports {N : RawIncidence} {atom : N.Atom} {bottom top : N.Port}
    (pair : N.Definition73SerialPairAt atom bottom top) :
    N.SerialAt atom (N.portEdge bottom) (N.portEdge top) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge pair.1, ?_, pair.2.2⟩
  exact (N.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨top, ((N.mem_topPortsAt _ _).mp pair.2.1).1,
      ((N.mem_topPortsAt _ _).mp pair.2.1).2, rfl⟩

theorem originalClass_eq_of_next
    {first second : (generalCutIncidence hp ha selection).Edge}
    (next : (generalCutIncidence hp ha selection).OSerialNext first second) :
    originalClass hp ha selection first = originalClass hp ha selection second := by
  let N := generalCutIncidence hp ha selection
  obtain ⟨atom, kind, serial⟩ := next
  obtain ⟨bottom, ba, bs, be⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  obtain ⟨top, ta, ts, te⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
  have pair : N.Definition73SerialPairAt atom bottom top :=
    ⟨(N.mem_bottomPortsAt _ _).mpr ⟨ba, bs⟩,
      (N.mem_topPortsAt _ _).mpr ⟨ta, ts⟩, by rw [be, te]; exact serial.2.2⟩
  have originalNext : M.OSerialNext (M.portEdge bottom) (M.portEdge top) :=
    ⟨atom, kind, serial_ports
      ((generalCut_definition73SerialPairAt_iff hp ha selection atom bottom top).mp pair)⟩
  rw [← be, ← te, originalClass_port, originalClass_port]
  exact Subtype.ext ((M.maximalOvSegmentEdges_eq_iff _ _).mpr
    (M.sameMaximalOvSegment_of_oSerialAdjacent (Or.inl originalNext)))

/-- Actual cut O-connectivity never joins different original classes.
Already affected ancestor classes are included, not silently excluded. -/
theorem originalClass_eq_of_same
    {first second : (generalCutIncidence hp ha selection).Edge}
    (same : (generalCutIncidence hp ha selection).SameMaximalOvSegment first second) :
    originalClass hp ha selection first = originalClass hp ha selection second := by
  induction same with
  | refl => rfl
  | tail _ step ih =>
      apply ih.trans
      rcases step with next | next
      · exact originalClass_eq_of_next hp ha selection next
      · exact (originalClass_eq_of_next hp ha selection next).symm

/-- The exact original coordinate read by a named cut edge. New fixed
copies read their specified actual class anchor, not an existential root. -/
def carrierSource : GeneralCutEdgeCarrier hp ha selection → M.Edge
  | .inl edge => edge.val
  | .inr ⟨edgeClass, .inl output⟩ =>
      (((originalBondOutputEquiv hp ha
        (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass)
        selection (affectedClass_selected_nonempty hp selection edgeClass)).symm output).val.val)
  | .inr ⟨edgeClass, .inr _copy⟩ =>
      (affectedAnchorBond hp ha selection edgeClass).val.val

def originalEdge (edge : (generalCutIncidence hp ha selection).Edge) : M.Edge :=
  carrierSource hp ha selection ((generalCutEdgeNaming hp ha selection).symm edge)

private theorem bond_class (edgeClass : M.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
    M.maximalOvSegmentOf bond.val.val = edgeClass := by
  apply (M.existsUnique_maximalOvSegment bond.val.val).unique
    (M.mem_maximalOvSegmentOf bond.val.val)
  rw [← canonicalOriginalSegment_edges hp edgeClass]
  exact List.mem_toFinset.mpr ((mem_bondsInSegment _ _).mp bond.property)

theorem originalEdge_class (edge : (generalCutIncidence hp ha selection).Edge) :
    M.maximalOvSegmentOf (originalEdge hp ha selection edge) =
      originalClass hp ha selection edge := by
  unfold originalEdge originalClass
  generalize (generalCutEdgeNaming hp ha selection).symm edge = named
  rcases named with untouched | ⟨edgeClass, output | copy⟩
  · rfl
  · exact bond_class hp edgeClass.val _
  · exact bond_class hp edgeClass.val _

/-- The combinatorial coordinate is the existing phase reader on EVERY
input, not merely on a support or almost-everywhere diagonal. -/
theorem phaseReader_eq_original (edge : (generalCutIncidence hp ha selection).Edge)
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d M) :
    generalCutPhaseReader hp ha selection d source edge =
      source (originalEdge hp ha selection edge) := by
  obtain ⟨named, rfl⟩ := (generalCutEdgeNaming hp ha selection).surjective edge
  unfold originalEdge
  rw [Equiv.symm_apply_apply]
  rcases named with untouched | ⟨edgeClass, output | copy⟩
  · exact generalCutPhaseReader_named_untouched hp ha selection d source untouched
  · exact generalCutPhaseReader_named_nonfixed hp ha selection d source edgeClass output
  · exact generalCutPhaseReader_named_new_fixed hp ha selection d source edgeClass copy

/-- The actual coordinates read from one terminal child O-class belong
to the SAME original class, even when that class was already cut. -/
theorem originalEdge_sameClass
    {first second : (generalCutIncidence hp ha selection).Edge}
    (same : (generalCutIncidence hp ha selection).SameMaximalOvSegment first second) :
    M.SameMaximalOvSegment
      (originalEdge hp ha selection first) (originalEdge hp ha selection second) := by
  apply (M.maximalOvSegmentEdges_eq_iff _ _).mp
  have classes := (originalEdge_class hp ha selection first).trans
    ((originalClass_eq_of_same hp ha selection same).trans
      (originalEdge_class hp ha selection second).symm)
  exact congrArg Subtype.val classes

end

end Boltzmann.Molecule.ActualCutClassReflection
