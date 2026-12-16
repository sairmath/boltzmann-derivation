module

public import Boltzmann.Molecule.Section14RootSegmentTopVolume

/-!
# The precise top input for the native root-segment backward comparison

The target top tuple is the original tuple read along the proved old-line
projection. At every new fixed top this is the original root phase; the
other top variables follow the actual volume-preserving complementary
chart. This identifies the exact inputs of the two independently defined
backward kernels, without assuming equality of those kernels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

/-- The relining's actual original-line projection; it need not be injective. -/
def lineOriginal : (incidence root).Line → M.Line := (raw root).toyCutRelineOldLine

theorem lineOriginal_named (edge : EdgeCarrier root) :
    lineOriginal root ((incidence root).lineOfEdge (edgeNaming root edge)) =
      M.lineOfEdge (originalEdge root edge) := by
  rw [lineOriginal, (raw root).toyCutRelineOldLine_lineOfEdge]
  change M.lineOfEdge (originalEdge root ((edgeNaming root).symm (edgeNaming root edge))) = _
  rw [Equiv.symm_apply_apply]

theorem complementLineEquiv_originalLine (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (line : ComplementTopLine path) :
    lineOriginal root (complementLineEquiv root path acyclic line).val = line.val := by
  let outputPath := incidence_linePathWellFormed root path acyclic
  rw [← outputPath.lineEnds.lineOfEdge_topEndOf (complementLineEquiv root path acyclic line).val,
    complementLineEquiv_top]
  change lineOriginal root ((incidence root).lineOfEdge
    (edgeNaming root (.inl _))) = _
  rw [lineOriginal_named]
  exact path.lineEnds.lineOfEdge_topEndOf line.val

private theorem fixedTop_originalLine
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (edge : FixedTopEdge (incidence root)) :
    lineOriginal root ((incidence root).lineOfEdge edge.1.val) = M.lineOfEdge root.1.1 := by
  rcases topEnd_classification root edge.val with ⟨original, copied⟩ | ⟨original, copied⟩
  · have form : M.edgeForm original.val = .nonemptyEnd .fixed := by
      have target := ((incidence root).mem_fixedEndEdges _).mp edge.property
      rw [← copied, topEndCopy_form] at target
      exact target
    rw [← copied]
    change lineOriginal root ((incidence root).lineOfEdge (edgeNaming root (.inl _))) = _
    rw [lineOriginal_named]
    exact congrArg M.lineOfEdge (uniqueFixed original.val form)
  · rw [copied, lineOriginal_named]
    exact (M.lineOfEdge_eq_of_sameMaximalOvSegment original.property.2).symm

/-- Extend the supplied old top tuple along the actual original-line projection. -/
def topInput {d : ℕ} (top : Definition73LinePhaseConfiguration d M) :
    Definition73LinePhaseConfiguration d (incidence root) := fun line => top (lineOriginal root line)

/-- The new native top split has exactly the original root at every fixed
top and the actual transformed complementary volume variable everywhere else. -/
theorem topInput_split {d : ℕ} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (fixed : FixedTopPhase d M) (other : ComplementTopPhase d path) :
    topInput root ((topSplit path).symm (fixed, other)) =
      (topSplit (incidence_linePathWellFormed root path acyclic)).symm
        (fun _ => fixed root, complementPhaseEquiv root path acyclic d other) := by
  let top := (topSplit path).symm (fixed, other)
  have sourceSplit : topSplit path top = (fixed, other) := (topSplit path).apply_symm_apply _
  rw [topSplit_apply] at sourceSplit
  apply (topSplit (incidence_linePathWellFormed root path acyclic)).injective
  rw [(topSplit (incidence_linePathWellFormed root path acyclic)).apply_symm_apply, topSplit_apply]
  apply Prod.ext
  · funext edge
    change top (lineOriginal root ((incidence root).lineOfEdge edge.1.1)) = fixed root
    rw [fixedTop_originalLine root uniqueFixed edge]
    exact congrFun (congrArg Prod.fst sourceSplit) root
  · funext line
    obtain ⟨original, rfl⟩ := (complementLineEquiv root path acyclic).surjective line
    change top (lineOriginal root (complementLineEquiv root path acyclic original).val) = _
    rw [complementLineEquiv_originalLine]
    have evaluated := MeasurableEquiv.piCongrLeft_apply_apply (complementLineEquiv root path acyclic)
      (β := fun _ => PhasePoint d) other original
    exact (congrFun (congrArg Prod.snd sourceSplit) original).trans evaluated.symm

end
end Boltzmann.Molecule.Section14RootSegment
