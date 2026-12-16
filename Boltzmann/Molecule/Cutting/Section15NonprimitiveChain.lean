module

public import Boltzmann.Molecule.Cutting.Section15NonprimitivePairObstruction
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore

/-!
# Section 15: an actual removed intermediate atom of a nonprimitive pair

Locked source: Lemma 12.6, page 135, and the second paragraph of the
proof of Proposition 15.1, page 185 of arXiv:2408.07818v3. In an all-C
molecule, an alternative chain has at least one intermediate atom. If
its shortcut is currently cut as thirty-three A, a first or last
intermediate atom has already been removed. This uses actual original
parents and fixed ports, not a supplied earlier-atom witness.

The physical specialization uses the pointwise parent-time order of the
same actual associated reduction. It makes no almost-everywhere to
arbitrary-trajectory inference. Turning the removed atom into an earlier
output, and refining the pair with actual output readers, are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
variable {M : RawIncidence}

/-- An alternative parent chain forces a removed strict intermediate
atom when the shortcut pair has the actual A subtype. -/
theorem section15_thirtyThreeA_removed_intermediate
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a b : M.Atom}
    (liveA : a ∈ S) (liveB : b ∈ S) (parent : M.Parent a b)
    (alternative : ∃ c, M.Parent a c ∧ Relation.TransGen M.Parent c b)
    (shape : M.PieceIsThirtyThreeA S {a, b}) :
    ∃ q, q ∉ S ∧ M.Precedes q a ∧ M.Precedes b q := by
  obtain ⟨c, first, rest⟩ := alternative
  obtain ⟨e, middle, last⟩ := Relation.TransGen.tail'_iff.mp rest
  have toLast : Relation.TransGen M.Parent a e := .head' first middle
  have firstDifferent : c ≠ b := by
    rintro rfl
    exact acyclic _ rest
  have lastDifferent : e ≠ a := by
    rintro rfl
    exact acyclic _ toLast
  rcases M.section15_thirtyThreeA_alternative_endpoint_removed path acyclic allC top bottom
    liveA liveB (acyclic.parent_ne parent) parent first last firstDifferent lastDifferent shape with
    firstGone | lastGone
  · exact ⟨c, firstGone, .single first, rest⟩
  · exact ⟨e, lastGone, toLast, .single last⟩

/-- The literal real-time gap controls the gaps to either endpoint of
every intermediate time. This keeps the original threshold unchanged. -/
theorem section15_time_gaps_le_of_between {ta tq tb threshold : ℝ}
    (lower : tb ≤ tq) (upper : tq ≤ ta) (close : |ta - tb| ≤ threshold) :
    |ta - tq| ≤ threshold ∧ |tb - tq| ≤ threshold := by
  rw [abs_of_nonneg (sub_nonneg.mpr (lower.trans upper))] at close
  rw [abs_of_nonneg (sub_nonneg.mpr upper), abs_of_nonpos (sub_nonpos.mpr lower)]
  constructor <;> linarith

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The removed intermediate atom lies strictly between the two literal
event times of this same physical reduction, including shifted layers. -/
theorem section15_thirtyThreeA_removed_intermediate_time
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (allC : data.IsCMolecule) {S : Finset data.incidence.Atom}
    {a b : data.incidence.Atom} (liveA : a ∈ S) (liveB : b ∈ S)
    (parent : data.incidence.Parent a b)
    (alternative : ∃ c, data.incidence.Parent a c ∧
      Relation.TransGen data.incidence.Parent c b)
    (shape : data.incidence.PieceIsThirtyThreeA S {a, b}) :
    ∃ q, q ∉ S ∧ r.events.eventTime b < r.events.eventTime q ∧
      r.events.eventTime q < r.events.eventTime a := by
  obtain ⟨q, gone, upper, lower⟩ :=
    RawIncidence.section15_thirtyThreeA_removed_intermediate
      r.moleculeWellFormed.linePathWellFormed r.moleculeWellFormed.parentAcyclic allC
      r.moleculeWellFormed.atomsHaveTwoTopPorts r.moleculeWellFormed.atomsHaveTwoBottomPorts
      liveA liveB parent alternative shape
  exact ⟨q, gone, r.eventTime_lt_of_precedes lower, r.eventTime_lt_of_precedes upper⟩

end
end Boltzmann.Molecule.AssociatedTopologicalReduction
