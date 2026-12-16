module

public import Boltzmann.Molecule.Definition812GeneralCutAnchors
public import Boltzmann.Molecule.Definition812GeneralCutPhaseVolume
public import Boltzmann.Molecule.Definition73FixedPhaseFiber

/-!
# Actual whole-cut phase readers on original bond diagonals

The star variables use the proved original-star/actual-cut-star coordinate
equivalence. The fixed variables use the exact inherited/new fixed-edge
decomposition: inherited fixed inputs are unchanged, and new copies read
the canonical ORIGINAL bond supplied by the mixed source segment. These
two genuine carrier blocks are glued by Definition 7.3's existing exact
star/fixed phase equivalence.

On assignments constant on the original bonds of each affected maximal
class, every actual cut port reads the SAME phase as its original edge.
This is conditional phase transport, not an unconditional incidence
commuting square. It proves neither support-to-measure equality nor a
whole singular-operator identity. In particular, the singleton-lowest-C
incoming anchor is not silently identified with an external bottom edge;
the literal paper prescription still needs its original-factor bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutPhaseReader

open AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutFixedData GeneralCutPhaseVolume GeneralCutAnchors

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom) (d : ℕ)

/-- Read inherited fixed inputs from their SAME original edges, and each
new fixed-copy input from its proved actual original-bond anchor. -/
def generalCutFixedBlockPhase (source : Definition73AllEdgePhaseConfiguration d M) :
    GeneralCutFixedBlocks hpath hacyclic selection → PhasePoint d
  | Sum.inl original => source original.val
  | Sum.inr block => source (affectedAnchorBond hpath hacyclic selection block.1).val.val

/-- Actual fixed coordinates, using the exact fixed-edge decomposition. -/
def generalCutFixedPhase (source : Definition73AllEdgePhaseConfiguration d M) :
    Definition73FixedPhaseConfiguration d (generalCutIncidence hpath hacyclic selection) :=
  fun edge => generalCutFixedBlockPhase hpath hacyclic selection d source
    (generalCutFixedEdgeEquiv hpath hacyclic selection edge)

/-- The whole target assignment uses the existing Definition 7.3 gluing,
the volume-preserving star-coordinate map, and the exact fixed carrier. -/
def generalCutPhaseReader (source : Definition73AllEdgePhaseConfiguration d M) :
    Definition73AllEdgePhaseConfiguration d (generalCutIncidence hpath hacyclic selection) :=
  definition73GlueFixedPhase d (generalCutIncidence hpath hacyclic selection)
    (generalCutFixedPhase hpath hacyclic selection d source)
    (generalCutStarPhaseMeasurableEquiv hpath hacyclic selection d
      (definition73RestrictStarPhase d M source))

theorem generalCutPhaseReader_star (source : Definition73AllEdgePhaseConfiguration d M)
    (edge : Definition73StarEdge (generalCutIncidence hpath hacyclic selection)) :
    generalCutPhaseReader hpath hacyclic selection d source edge.val =
      source (generalCutStarEdgeEquiv hpath hacyclic selection edge).val := by
  unfold generalCutPhaseReader
  rw [definition73GlueFixedPhase_apply_star, generalCutStarPhaseMeasurableEquiv_apply]
  rfl

theorem generalCutPhaseReader_fixed (source : Definition73AllEdgePhaseConfiguration d M)
    (edge : Definition73FixedEdge (generalCutIncidence hpath hacyclic selection)) :
    generalCutPhaseReader hpath hacyclic selection d source edge.val =
      generalCutFixedBlockPhase hpath hacyclic selection d source
        (generalCutFixedEdgeEquiv hpath hacyclic selection edge) := by
  unfold generalCutPhaseReader
  rw [definition73GlueFixedPhase_apply_fixed]
  rfl

/-- A genuinely inherited original fixed input is kept without any
diagonal, regularity, fullness or positivity hypothesis. -/
theorem generalCutPhaseReader_inherited_fixed
    (source : Definition73AllEdgePhaseConfiguration d M) (edge : Definition73FixedEdge M) :
    generalCutPhaseReader hpath hacyclic selection d source
      ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm (Sum.inl edge)).val =
        source edge.val := by
  rw [generalCutPhaseReader_fixed, Equiv.apply_symm_apply]
  rfl

/-- In particular, original fixed parameters remain exactly the supplied
parameters when the original assignment is itself glued from star/fixed data. -/
theorem generalCutPhaseReader_preserves_supplied_fixed
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (originalStar : Definition73StarPhaseConfiguration d M)
    (edge : Definition73FixedEdge M) :
    generalCutPhaseReader hpath hacyclic selection d
      (definition73GlueFixedPhase d M originalFixed originalStar)
      ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm (Sum.inl edge)).val =
        originalFixed edge := by
  rw [generalCutPhaseReader_inherited_fixed, definition73GlueFixedPhase_apply_fixed]

/-- Every untouched edge, not only a fixed edge, retains its original
phase. Empty and inherited free ends are included literally. -/
theorem generalCutPhaseReader_named_untouched
    (source : Definition73AllEdgePhaseConfiguration d M)
    (edge : UntouchedOriginalEdge hpath selection) :
    generalCutPhaseReader hpath hacyclic selection d source
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inl edge)) = source edge.val := by
  classical
  by_cases fixed : M.edgeForm edge.val = .nonemptyEnd .fixed
  · let original : Definition73FixedEdge M :=
      ⟨edge.val, (M.mem_fixedEndEdges edge.val).mpr fixed⟩
    have same : originalFixedUntouched hpath selection original = edge := Subtype.ext rfl
    have evaluate := generalCutPhaseReader_inherited_fixed
      hpath hacyclic selection d source original
    rw [generalCutFixedEdgeEquiv_symm_original_val, same] at evaluate
    exact evaluate
  · have evaluate := generalCutPhaseReader_star hpath hacyclic selection d source
      (generalCutStarNamedEquiv hpath hacyclic selection ⟨Sum.inl edge, fixed⟩)
    rw [generalCutStarEdgeEquiv_untouched] at evaluate
    simpa only [generalCutStarNamedEquiv_val] using evaluate

/-- The nonfixed local branch reads the exact ORIGINAL bond supplied by
the nearest-selected label equivalence, not an arbitrary incident bond. -/
theorem generalCutPhaseReader_named_nonfixed
    (source : Definition73AllEdgePhaseConfiguration d M)
    (edgeClass : AffectedOriginalClass hpath selection)
    (output : OriginalOrderedOutput hpath hacyclic
      (canonicalOriginalSegment hpath edgeClass.val)
      (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
      (affectedClass_atoms_nonempty hpath selection edgeClass)
      selection (affectedClass_selected_nonempty hpath selection edgeClass)) :
    generalCutPhaseReader hpath hacyclic selection d source
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, Sum.inl output⟩)) =
        source (((originalBondOutputEquiv hpath hacyclic
          (canonicalOriginalSegment hpath edgeClass.val)
          (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
          (affectedClass_atoms_nonempty hpath selection edgeClass)
          selection (affectedClass_selected_nonempty hpath selection edgeClass)).symm
            output).val.val) := by
  let localEdge : AffectedNonfixedCutEdge hpath hacyclic selection edgeClass :=
    ⟨Sum.inl output, orderedOutput_not_fixed _ _ output⟩
  have evaluate := generalCutPhaseReader_star hpath hacyclic selection d source
    (generalCutStarNamedEquiv hpath hacyclic selection
      ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩)
  rw [generalCutStarEdgeEquiv_affected] at evaluate
  exact evaluate

/-- Every new fixed copy reads the canonical original bond in its SAME
affected class, independently of the local fixed-copy identity. -/
theorem generalCutPhaseReader_named_new_fixed
    (source : Definition73AllEdgePhaseConfiguration d M)
    (edgeClass : AffectedOriginalClass hpath selection)
    (copy : AffectedFixedCopy hpath hacyclic selection edgeClass) :
    generalCutPhaseReader hpath hacyclic selection d source
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) =
        source (affectedAnchorBond hpath hacyclic selection edgeClass).val.val := by
  have evaluate := generalCutPhaseReader_fixed hpath hacyclic selection d source
    ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm (Sum.inr ⟨edgeClass, copy⟩))
  rw [Equiv.apply_symm_apply, generalCutFixedEdgeEquiv_symm_new_val] at evaluate
  exact evaluate

/-- A genuine condition on the SAME original phase assignment: each
affected maximal original bond family lies on its own bond diagonal. No
equality with inherited ends or C-external edges is imposed or inferred. -/
def OriginalAffectedBondDiagonal (source : Definition73AllEdgePhaseConfiguration d M) : Prop :=
  ∀ edgeClass : AffectedOriginalClass hpath selection,
    ∀ first second : OriginalBond (canonicalOriginalSegment hpath edgeClass.val),
      source first.val.val = source second.val.val

/-- Every actual original bond port in an affected class has the same
phase after cutting ON the original bond diagonal. The edge identities
may differ, and the proof uses their actual membership in the SAME class. -/
theorem generalCutPhaseReader_affected_port
    (source : Definition73AllEdgePhaseConfiguration d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d source)
    (block : AffectedOriginalPortBlocks hpath selection) :
    generalCutPhaseReader hpath hacyclic selection d source
      ((generalCutIncidence hpath hacyclic selection).portEdge block.2.val) =
        source (M.portEdge block.2.val) := by
  change generalCutPhaseReader hpath hacyclic selection d source
    ((generalCutRaw hpath hacyclic selection).portEdge block.2.val) = _
  rw [generalCutRaw_portEdge_affected]
  generalize localEq : affectedClassPortEdge hpath hacyclic selection block.1 block.2 = localEdge
  rcases localEdge with output | copy
  · rw [generalCutPhaseReader_named_nonfixed]
    exact diagonal block.1 _
      (originalBondAtPort (canonicalOriginalSegment hpath block.1.val) block.2)
  · rw [generalCutPhaseReader_named_new_fixed]
    exact diagonal block.1 _
      (originalBondAtPort (canonicalOriginalSegment hpath block.1.val) block.2)

/-- Whole-cut literal port-phase transport. Untouched ports include all
inherited ends; affected ports are covered uniquely by the proved original
maximal-class decomposition. No output cover or regularity is assumed. -/
theorem generalCutPhaseReader_port
    (source : Definition73AllEdgePhaseConfiguration d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d source) (port : M.Port) :
    generalCutPhaseReader hpath hacyclic selection d source
      ((generalCutIncidence hpath hacyclic selection).portEdge port) =
        source (M.portEdge port) := by
  obtain ⟨entry, rfl⟩ := (affectedSegmentPortEquiv hpath selection).symm.surjective port
  rcases entry with untouched | block
  · change generalCutPhaseReader hpath hacyclic selection d source
      ((generalCutRaw hpath hacyclic selection).portEdge untouched.val) =
        source (M.portEdge untouched.val)
    rw [generalCutRaw_portEdge_untouched hpath hacyclic selection untouched.val untouched.property]
    exact generalCutPhaseReader_named_untouched hpath hacyclic selection d source _
  · exact generalCutPhaseReader_affected_port hpath hacyclic selection d source diagonal block

/-- The complete port phase function is unchanged; atoms and sides were
already retained literally by the actual general-cut incidence. -/
theorem generalCutPhaseReader_port_function
    (source : Definition73AllEdgePhaseConfiguration d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d source) :
    (fun port : M.Port => generalCutPhaseReader hpath hacyclic selection d source
      ((generalCutIncidence hpath hacyclic selection).portEdge port)) =
      fun port : M.Port => source (M.portEdge port) := by
  funext port
  exact generalCutPhaseReader_port hpath hacyclic selection d source diagonal port

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutPhaseReader
