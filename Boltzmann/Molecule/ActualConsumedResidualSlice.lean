module

public import Boltzmann.Molecule.Definition814ActualMaskedBranchRemainder

/-!
# The literal complementary residual slice of an actual cut


Proposition 8.14 and Remark 8.15, printed pp. 72--74. The removed coordinates
are exactly the already constructed actualConsumedMask of original
atom/Bool serial branches. False is the first vector residual, true the
second. EVERY atom's scalar radius-minus-epsilon residual is retained.

The complementary projection has a continuous zero-insertion right inverse.
For the literal printed residual, reconstruction is equivalent to the
existing original affected-bond diagonal, not a supplied transport law.
The actual vector-chain source supplies this reconstruction almost everywhere
at every original fixed tuple, simultaneously for all real epsilon and clocks.
Its reader still retains the original untouched, inherited and empty edges.

These are exact coordinate and own-source support statements. They assert
neither scalar-one hybrid/history volume transport nor a radial Jacobian,
profile limit, target contact law, or unrestricted Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualConsumedResidualSlice

open Classical MeasureTheory
open ActualMaskedBranchRemainder
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.OriginalVectorChart
open RawIncidence.OvSegment.OriginalVectorMeasure
open RawIncidence.OvSegment.GeneralCutPhaseReader

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (selection : Finset M.Atom)

/-- Only unconsumed ORIGINAL vector coordinates are retained, together with
all original scalar radial residuals. Empty finite carriers are included. -/
abbrev ComplementResidual (d : ℕ) :=
  ({coordinate : M.Atom × Bool //
      coordinate ∉ actualConsumedMask hpath presentations selection} → PhasePoint d) ×
    (M.Atom → ℝ)

private def vectorResidual (residual : M.Atom → Definition73LocalPhaseTimeOutput d)
    (coordinate : M.Atom × Bool) : PhasePoint d :=
  if coordinate.2 then (residual coordinate.1).1.2 else (residual coordinate.1).1.1

/-- Restrict the two ordered vector slots to the actual complement; retain
the scalar residual at every atom without reindexing the atom carrier. -/
def projectResidual (residual : M.Atom → Definition73LocalPhaseTimeOutput d) :
    ComplementResidual hpath presentations selection d :=
  (fun coordinate => vectorResidual residual coordinate.1, fun atom => (residual atom).2)

/-- Insert zero at exactly the actual consumed O-vector slots. This never
zeros an unconsumed C/O slot or any scalar radial residual. -/
def insertConsumedZero (complement : ComplementResidual hpath presentations selection d) :
    M.Atom → Definition73LocalPhaseTimeOutput d := fun atom =>
  ((if member : (atom, false) ∈ actualConsumedMask hpath presentations selection then 0
    else complement.1 ⟨(atom, false), member⟩,
    if member : (atom, true) ∈ actualConsumedMask hpath presentations selection then 0
    else complement.1 ⟨(atom, true), member⟩), complement.2 atom)

private theorem vectorResidual_insertConsumedZero
    (complement : ComplementResidual hpath presentations selection d)
    (coordinate : M.Atom × Bool) :
    vectorResidual (insertConsumedZero hpath presentations selection complement) coordinate =
      if member : coordinate ∈ actualConsumedMask hpath presentations selection then 0
      else complement.1 ⟨coordinate, member⟩ := by
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> rfl

/-- Ordinary measurable coordinate projection, not an asserted measure law. -/
theorem measurable_projectResidual :
    Measurable (projectResidual (d := d) hpath presentations selection) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    rintro ⟨⟨atom, branch⟩, _⟩
    cases branch
    · change Measurable (fun residual : M.Atom → Definition73LocalPhaseTimeOutput d =>
        (residual atom).1.1)
      fun_prop
    · change Measurable (fun residual : M.Atom → Definition73LocalPhaseTimeOutput d =>
        (residual atom).1.2)
      fun_prop
  · apply Measurable.of_eval
    intro atom
    exact ((measurable_pi_apply atom).snd)

/-- Continuity is pointwise in the actual complement coordinates. It will
allow continuity at zero to be composed with this exact slice. -/
theorem continuous_insertConsumedZero :
    Continuous (insertConsumedZero (d := d) hpath presentations selection) := by
  apply continuous_pi
  intro atom
  by_cases first : (atom, false) ∈ actualConsumedMask hpath presentations selection <;>
    by_cases second : (atom, true) ∈ actualConsumedMask hpath presentations selection <;>
    simp only [insertConsumedZero, first, second, ↓reduceDIte] <;> fun_prop

/-- The distinguished residual stays literally zero, including all clocks'
radial residual coordinates. -/
theorem insertConsumedZero_zero :
    insertConsumedZero (d := d) hpath presentations selection 0 = 0 := by
  funext atom
  simp [insertConsumedZero]

/-- No complementary vector or scalar coordinate is lost by zero insertion. -/
theorem projectResidual_insertConsumedZero
    (complement : ComplementResidual hpath presentations selection d) :
    projectResidual hpath presentations selection
      (insertConsumedZero hpath presentations selection complement) = complement := by
  apply Prod.ext
  · funext coordinate
    change vectorResidual (insertConsumedZero hpath presentations selection complement)
      coordinate.1 = complement.1 coordinate
    rw [vectorResidual_insertConsumedZero, dite_eq_right coordinate.2]
  · rfl

/-- The image is exactly the literal zero-coordinate slice, with no
condition on ANY complementary vector or scalar radial coordinate. -/
theorem insertConsumedZero_projectResidual_iff
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) :
    insertConsumedZero hpath presentations selection
        (projectResidual hpath presentations selection residual) = residual ↔
      ∀ coordinate ∈ actualConsumedMask hpath presentations selection,
        (if coordinate.2 then (residual coordinate.1).1.2
          else (residual coordinate.1).1.1) = 0 := by
  constructor
  · intro recovered coordinate member
    have same := congrArg (fun tuple : M.Atom → Definition73LocalPhaseTimeOutput d =>
      vectorResidual tuple coordinate) recovered
    rw [vectorResidual_insertConsumedZero, dite_eq_left member] at same
    exact same.symm
  · intro zero
    have readers (coordinate : M.Atom × Bool) :
        vectorResidual (insertConsumedZero hpath presentations selection
          (projectResidual hpath presentations selection residual)) coordinate =
            vectorResidual residual coordinate := by
      rw [vectorResidual_insertConsumedZero]
      by_cases member : coordinate ∈ actualConsumedMask hpath presentations selection
      · rw [dite_eq_left member]
        exact (zero coordinate member).symm
      · rw [dite_eq_right member]
        rfl
    funext atom
    exact Prod.ext (Prod.ext (readers (atom, false)) (readers (atom, true))) rfl

/-- The existing actual neighbor/branch matching turns the exact residual
slice into precisely the original affected-bond diagonal. No O-copy law or
diagonal is added as a hypothesis. All real epsilon and clocks are retained. -/
theorem literalResidual_reconstruction_iff_diagonal (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    insertConsumedZero hpath presentations selection
        (projectResidual hpath presentations selection
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state)) =
      definition73AllEdgeLiteralPrintedResidual presentations epsilon state ↔
        OriginalAffectedBondDiagonal hpath selection d state.1 := by
  rw [insertConsumedZero_projectResidual_iff]
  exact actualConsumedEquations_iff_originalAffectedBondDiagonal
    hpath presentations selection epsilon state

/-- At EVERY supplied original fixed tuple, the existing vector-chain
measure supplies reconstruction on one AE set for ALL signed clocks and
ALL real epsilon. This is an own-source assertion, not an ambient AE trace. -/
theorem ae_originalVectorBlock_literalResidual_reconstruction
    (hacyclic : M.ParentAcyclic) (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ block ∂originalVectorBlockMeasure hpath hacyclic selection d,
      ∀ (epsilon : ℝ) (times : Definition73RealAtomTimes M),
        let residual := definition73AllEdgeLiteralPrintedResidual presentations epsilon
          (originalVectorAllEdgeReader hpath selection d fixed block, times)
        insertConsumedZero hpath presentations selection
          (projectResidual hpath presentations selection residual) = residual := by
  filter_upwards [ae_originalVectorBlock_diagonal hpath hacyclic selection d fixed]
    with block diagonal
  intro epsilon times
  exact (literalResidual_reconstruction_iff_diagonal hpath presentations selection
    epsilon (originalVectorAllEdgeReader hpath selection d fixed block, times)).mpr diagonal

end

end Boltzmann.Molecule.ActualConsumedResidualSlice
