module

public import Boltzmann.Estimates.Prop1213ActualPLAscent

/-!
# Actual thin interval geometry from literal parent order

All O deletions have already occurred in the target molecule, whose stored
refinement has empty deleted set. Its proved parent-thin order gives order
along actual particle lines directly. Order-convex thin regions therefore
satisfy Remark 10.5, without complete Refinement.WellFormed or an assumed
survivor-convexity certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

private theorem chain_order (data : MoleculeData) (R : data.layers.Refinement)
    (parent : ∀ first second, data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    {Q : data.incidence.Atom → Prop} {high low : data.incidence.Atom}
    (chain : Relation.ReflTransGen
      (fun first second => data.incidence.Parent first second ∧ Q first ∧ Q second) high low) :
    (R.thinLayer low).Le (R.thinLayer high) := by
  induction chain with
  | refl => exact ThinLayer.le_refl _
  | tail _ step ih => exact ThinLayer.le_trans (parent _ _ step.1) ih

/-- The actual thin order is monotone between atoms on an actual line,
derived from the source's parent order and the target's own line traversal. -/
theorem q1213_actual_thin_order_between
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (parent : ∀ first second, data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    {line : data.incidence.Line} {first middle last : data.incidence.Atom}
    (between : data.incidence.R105Between line first middle last) :
    (R.thinLayer first).Le (R.thinLayer middle) ∧ (R.thinLayer middle).Le (R.thinLayer last) := by
  obtain ⟨firstEdge, middleEdge, lastEdge, firstLine, firstBottom, middleBottom, lastBottom,
    firstPrecedes, lastPrecedes⟩ := between
  have middleLine : data.incidence.lineOfEdge middleEdge = line :=
    (data.incidence.lineOfEdge_eq_of_edgePrecedes firstPrecedes).symm.trans firstLine
  exact ⟨chain_order data R parent
      (data.incidence.r105ParentChain_of_edgePrecedes wf.linePathWellFormed firstBottom middleBottom firstLine firstPrecedes),
    chain_order data R parent
      (data.incidence.r105ParentChain_of_edgePrecedes wf.linePathWellFormed middleBottom lastBottom middleLine lastPrecedes)⟩

/-- Any order-convex thin region in the actual empty-deletion refinement
is line convex. No target root or all-fiber forest property is used. -/
theorem q1213_actual_thin_region_line_convex
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (parent : ∀ first second, data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (A : Finset data.incidence.Atom) (P : ThinLayer data.layers.bounds → Prop)
    (membership : ∀ atom, atom ∈ A ↔ atom ∉ R.deleted ∧ P (R.thinLayer atom))
    (convex : ∀ first middle last : ThinLayer data.layers.bounds,
      P first → P last → first.Le middle → middle.Le last → P middle) :
    data.incidence.r105LineConvex A := by
  intro line first middle last firstIn lastIn between
  obtain ⟨lower, upper⟩ := q1213_actual_thin_order_between data wf R parent between
  apply (membership middle).mpr
  exact ⟨by rw [empty]; exact Finset.notMem_empty _,
    convex _ _ _ ((membership first).mp firstIn).2 ((membership last).mp lastIn).2 lower upper⟩

/-- The same actual region has the component uniqueness form of Remark
10.5 required by the ascent and Proposition 12.13 component counts. -/
theorem q1213_actual_thin_region_remark105
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (parent : ∀ first second, data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (A : Finset data.incidence.Atom) (P : ThinLayer data.layers.bounds → Prop)
    (membership : ∀ atom, atom ∈ A ↔ atom ∉ R.deleted ∧ P (R.thinLayer atom))
    (convex : ∀ first middle last : ThinLayer data.layers.bounds,
      P first → P last → first.Le middle → middle.Le last → P middle) :
    data.incidence.b1213Remark105 A :=
  data.incidence.r105Remark105i_b1213 wf.linePathWellFormed
    (q1213_actual_thin_region_line_convex data wf R empty parent A P membership convex)

end Boltzmann.HardSphere
