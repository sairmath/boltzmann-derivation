module

public import Boltzmann.Molecule.Definition812GeneralCutPhaseReader

/-!
# Exact original integrated-edge chart for the affected vector chains

This chart uses the already proved decomposition of ORIGINAL star edges
into untouched original nonfixed edges and ORIGINAL bonds of affected
maximal classes. The inverse retains every literal original edge reader.
Original fixed parameters are then glued unchanged, not integrated as new
free variables. Inherited free ends and empty edges remain in the untouched
nonfixed carrier. No count-based replacement carrier is introduced.

The chart is only a coordinate statement; it supplies no claim that a
vector-only chain measure is the complete paper contact/flux/Q operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalVectorChart

open MeasureTheory AffectedSegmentPorts GeneralCutRaw GeneralCutStarData

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) (d : ℕ)

/-- All original nonfixed edges outside affected bond blocks, including
inherited free and empty ends, with their literal original identities. -/
abbrev OriginalUntouchedStar :=
  {edge : UntouchedOriginalEdge hpath selection //
    M.edgeForm edge.val ≠ .nonemptyEnd .fixed}

/-- Independent phases on the actual original affected-bond carriers. -/
abbrev OriginalAffectedBondPhases :=
  ∀ edgeClass : AffectedOriginalClass hpath selection,
    OriginalBond (canonicalOriginalSegment hpath edgeClass.val) → PhasePoint d

/-- Exact original integration blocks; inherited fixed inputs are absent. -/
abbrev OriginalVectorPhaseBlocks :=
  (OriginalUntouchedStar hpath selection → PhasePoint d) ×
    OriginalAffectedBondPhases hpath selection d

/-- Restore the original star edge through the genuine edge-class chart. -/
def originalVectorStarReader (block : OriginalVectorPhaseBlocks hpath selection d) :
    Definition73StarPhaseConfiguration d M :=
  fun edge => match (originalStarBlockEquiv hpath selection).symm edge with
    | Sum.inl untouched => block.1 untouched
    | Sum.inr affected => block.2 affected.1 affected.2

theorem originalVectorStarReader_untouched
    (block : OriginalVectorPhaseBlocks hpath selection d)
    (edge : OriginalUntouchedStar hpath selection) :
    originalVectorStarReader hpath selection d block
      (originalStarBlockEquiv hpath selection (Sum.inl edge)) = block.1 edge := by
  unfold originalVectorStarReader
  rw [Equiv.symm_apply_apply]

theorem originalVectorStarReader_bond
    (block : OriginalVectorPhaseBlocks hpath selection d)
    (edgeClass : AffectedOriginalClass hpath selection)
    (bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) :
    originalVectorStarReader hpath selection d block
      (originalStarBlockEquiv hpath selection (Sum.inr ⟨edgeClass, bond⟩)) =
        block.2 edgeClass bond := by
  unfold originalVectorStarReader
  rw [Equiv.symm_apply_apply]

/-- Read every independent original coordinate back from the same source. -/
def originalVectorStarUnpack (source : Definition73StarPhaseConfiguration d M) :
    OriginalVectorPhaseBlocks hpath selection d :=
  (fun edge => source (originalStarBlockEquiv hpath selection (Sum.inl edge)),
    fun edgeClass bond => source
      (originalStarBlockEquiv hpath selection (Sum.inr ⟨edgeClass, bond⟩)))

theorem originalVectorStarUnpack_reader
    (block : OriginalVectorPhaseBlocks hpath selection d) :
    originalVectorStarUnpack hpath selection d
      (originalVectorStarReader hpath selection d block) = block := by
  apply Prod.ext
  · funext edge
    exact originalVectorStarReader_untouched hpath selection d block edge
  · funext edgeClass bond
    exact originalVectorStarReader_bond hpath selection d block edgeClass bond

theorem originalVectorStarReader_unpack (source : Definition73StarPhaseConfiguration d M) :
    originalVectorStarReader hpath selection d
      (originalVectorStarUnpack hpath selection d source) = source := by
  funext edge
  obtain ⟨entry, rfl⟩ := (originalStarBlockEquiv hpath selection).surjective edge
  rcases entry with untouched | ⟨edgeClass, bond⟩
  · rw [originalVectorStarReader_untouched]
    rfl
  · rw [originalVectorStarReader_bond]
    rfl

theorem measurable_originalVectorStarReader :
    Measurable (originalVectorStarReader hpath selection d) := by
  refine measurable_pi_iff.mpr fun edge => ?_
  unfold originalVectorStarReader
  rcases (originalStarBlockEquiv hpath selection).symm edge with untouched | ⟨edgeClass, bond⟩
  · exact (measurable_pi_apply untouched).comp measurable_fst
  · exact (measurable_pi_apply bond).comp
      ((measurable_pi_apply edgeClass).comp measurable_snd)

theorem measurable_originalVectorStarUnpack :
    Measurable (originalVectorStarUnpack hpath selection d) := by
  apply Measurable.prodMk
  · exact measurable_pi_iff.mpr fun edge => measurable_pi_apply _
  · exact measurable_pi_iff.mpr fun edgeClass =>
      measurable_pi_iff.mpr fun bond => measurable_pi_apply _

/-- Both directions of the exact original-star chart are measurable. -/
def originalVectorStarPhaseEquiv :
    OriginalVectorPhaseBlocks hpath selection d ≃ᵐ Definition73StarPhaseConfiguration d M where
  toFun := originalVectorStarReader hpath selection d
  invFun := originalVectorStarUnpack hpath selection d
  left_inv := originalVectorStarUnpack_reader hpath selection d
  right_inv := originalVectorStarReader_unpack hpath selection d
  measurable_toFun := measurable_originalVectorStarReader hpath selection d
  measurable_invFun := measurable_originalVectorStarUnpack hpath selection d

/-- The exact all-edge source reader with ORIGINAL fixed parameters held
fixed. It is not a map which replaces inherited ends by diagonal phases. -/
def originalVectorAllEdgeReader (fixed : Definition73FixedPhaseConfiguration d M)
    (block : OriginalVectorPhaseBlocks hpath selection d) :
    Definition73AllEdgePhaseConfiguration d M :=
  definition73GlueFixedPhase d M fixed (originalVectorStarReader hpath selection d block)

theorem measurable_originalVectorAllEdgeReader (fixed : Definition73FixedPhaseConfiguration d M) :
    Measurable (originalVectorAllEdgeReader hpath selection d fixed) :=
  (measurable_definition73GlueFixedPhase d M fixed).comp
    (measurable_originalVectorStarReader hpath selection d)

/-- Literal original bond coordinates agree with their own independent
class block, with no diagonal condition. -/
theorem originalVectorAllEdgeReader_bond
    (fixed : Definition73FixedPhaseConfiguration d M)
    (block : OriginalVectorPhaseBlocks hpath selection d)
    (edgeClass : AffectedOriginalClass hpath selection)
    (bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) :
    originalVectorAllEdgeReader hpath selection d fixed block bond.val.val =
      block.2 edgeClass bond := by
  have evaluate := definition73GlueFixedPhase_apply_star d M fixed
    (originalVectorStarReader hpath selection d block)
    (originalStarBlockEquiv hpath selection (Sum.inr ⟨edgeClass, bond⟩))
  rw [originalVectorStarReader_bond] at evaluate
  exact evaluate

/-- Literal untouched nonfixed coordinates, including inherited free and
empty ends, are unchanged and remain independent of the vector chains. -/
theorem originalVectorAllEdgeReader_untouched
    (fixed : Definition73FixedPhaseConfiguration d M)
    (block : OriginalVectorPhaseBlocks hpath selection d)
    (edge : OriginalUntouchedStar hpath selection) :
    originalVectorAllEdgeReader hpath selection d fixed block edge.val.val = block.1 edge := by
  have evaluate := definition73GlueFixedPhase_apply_star d M fixed
    (originalVectorStarReader hpath selection d block)
    (originalStarBlockEquiv hpath selection (Sum.inl edge))
  rw [originalVectorStarReader_untouched] at evaluate
  exact evaluate

/-- Every original fixed end keeps its externally supplied phase, pointwise. -/
theorem originalVectorAllEdgeReader_fixed
    (fixed : Definition73FixedPhaseConfiguration d M)
    (block : OriginalVectorPhaseBlocks hpath selection d) (edge : Definition73FixedEdge M) :
    originalVectorAllEdgeReader hpath selection d fixed block edge.val = fixed edge :=
  definition73GlueFixedPhase_apply_fixed d M fixed
    (originalVectorStarReader hpath selection d block) edge

end
end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalVectorChart
