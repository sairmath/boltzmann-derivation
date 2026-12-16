module

public import Boltzmann.Molecule.Section14RootSegmentTopEnds

/-!
# Native complementary top volume for the root-segment split

Every new top is fixed. The literal retained old ends therefore give a
bijection of the old and new complementary top carriers, including empty
ends. The actual line-end equivalences convert this to the complementary
line variables used by retainedFixedTopKernel, with their native volume.
No volume on newly fixed copies and no extra scalar factor is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

private abbrev ComplementEnd (N : RawIncidence) := {edge : N.TopEnd // edge.val ∉ N.fixedEndEdges}

private def complementEndCopy (edge : ComplementEnd M) : ComplementEnd (incidence root) :=
  ⟨topEndCopy root edge.val, by
    intro fixed
    have form := ((incidence root).mem_fixedEndEdges _).mp fixed
    rw [topEndCopy_form] at form
    exact edge.property ((M.mem_fixedEndEdges _).mpr form)⟩

private theorem complementEndCopy_bijective : Function.Bijective (complementEndCopy root) := by
  constructor
  · intro first second equal
    exact Subtype.ext (topEndCopy_injective root (congrArg Subtype.val equal))
  · intro edge
    rcases topEnd_classification root edge.val with ⟨original, copied⟩ | ⟨original, copied⟩
    · have notFixed : original.val ∉ M.fixedEndEdges := by
        intro fixed
        have form := (topEndCopy_form root original).trans ((M.mem_fixedEndEdges _).mp fixed)
        rw [copied] at form
        exact edge.property (((incidence root).mem_fixedEndEdges _).mpr form)
      exact ⟨⟨original, notFixed⟩, Subtype.ext copied⟩
    · have form : (incidence root).edgeForm edge.val.val = .nonemptyEnd .fixed := by
        rw [copied]
        exact raw_edgeForm_named root _
      exact False.elim (edge.property (((incidence root).mem_fixedEndEdges _).mpr form))

private def complementEndEquiv : ComplementEnd M ≃ ComplementEnd (incidence root) :=
  Equiv.ofBijective (complementEndCopy root) (complementEndCopy_bijective root)

private def complementLineEndEquiv {N : RawIncidence} (path : N.LinePathWellFormed) :
    ComplementTopLine path ≃ ComplementEnd N :=
  Equiv.subtypeEquiv path.lineEnds.lineEquivTopEnd (fun _ => Iff.rfl)

/-- Exact native complementary line variables through their actual top ends. -/
def complementLineEquiv (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) :
    ComplementTopLine path ≃ ComplementTopLine (incidence_linePathWellFormed root path acyclic) :=
  (complementLineEndEquiv path).trans ((complementEndEquiv root).trans
    (complementLineEndEquiv (incidence_linePathWellFormed root path acyclic)).symm)

/-- The new complementary line's top is the retained original top, literally. -/
theorem complementLineEquiv_top (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (line : ComplementTopLine path) :
    (incidence_linePathWellFormed root path acyclic).lineEnds.topEndOf
        (complementLineEquiv root path acyclic line).val =
      topEndCopy root (path.lineEnds.topEndOf line.val) := by
  change (incidence_linePathWellFormed root path acyclic).lineEnds.topEndOf
    ((incidence root).lineOfEdge (topEndCopy root (path.lineEnds.topEndOf line.val)).val) = _
  exact (incidence_linePathWellFormed root path acyclic).lineEnds.topEndOf_lineOfEdge _

def complementPhaseEquiv (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (d : ℕ) :
    ComplementTopPhase d path ≃ᵐ
      ComplementTopPhase d (incidence_linePathWellFormed root path acyclic) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : ComplementTopLine (incidence_linePathWellFormed root path acyclic) => PhasePoint d)
    (complementLineEquiv root path acyclic)

/-- These are precisely the existing retained kernels' complementary top volumes. -/
theorem measurePreserving_complementPhaseEquiv (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (d : ℕ) :
    MeasurePreserving (complementPhaseEquiv root path acyclic d) volume volume :=
  volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine (incidence_linePathWellFormed root path acyclic) => PhasePoint d)
    (complementLineEquiv root path acyclic)

end
end Boltzmann.Molecule.Section14RootSegment
