module

public import Boltzmann.Estimates.Prop1213ActualThinConvexity

/-!
# Canonical actual ascent intervals

The counted atoms start at a specified thin index of the bottom physical
layer and include all higher physical layers through a specified top.
Every region law, including Remark 10.5, follows from actual parent-thin
order and the empty deletion field. This will identify the trimmed band
intervals consumed by the original component-count inequalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Literal current atoms in an ascent interval with a bottom thin cut. -/
noncomputable def q1213AscentAtoms (data : MoleculeData) (R : data.layers.Refinement)
    (lo hi : AtomLayer data.layers.bounds) (cut : ℕ) : Finset data.incidence.Atom := by
  classical
  exact R.survivors.filter fun atom =>
    lo.val ≤ (data.layers.atomLayer atom).val ∧ (data.layers.atomLayer atom).val ≤ hi.val ∧
      ((data.layers.atomLayer atom).val = lo.val → cut ≤ R.index atom)

theorem q1213_mem_ascent_atoms (data : MoleculeData) (R : data.layers.Refinement)
    (lo hi : AtomLayer data.layers.bounds) (cut : ℕ) (atom : data.incidence.Atom) :
    atom ∈ q1213AscentAtoms data R lo hi cut ↔ atom ∉ R.deleted ∧
      lo.val ≤ (data.layers.atomLayer atom).val ∧ (data.layers.atomLayer atom).val ≤ hi.val ∧
        ((data.layers.atomLayer atom).val = lo.val → cut ≤ R.index atom) := by
  classical
  simp only [q1213AscentAtoms, Finset.mem_filter, R.mem_survivors]

/-- Construct the actual geometry for every such interval, with its
component uniqueness derived from actual line convexity. -/
theorem q1213_actual_interval_ascent_region
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (gamma : ℕ)
    (empty : R.deleted = ∅)
    (parent : ∀ first second, data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (lo hi : AtomLayer data.layers.bounds) (ascending : lo.val ≤ hi.val) (cut : ℕ) :
    q1213AscentRegion data R gamma (q1213AscentAtoms data R lo hi cut) lo hi cut := by
  refine ⟨ascending, ?_, ?_, ?_, ?_, ?_⟩
  · refine q1213_actual_thin_region_remark105 data wf R empty parent _
      (fun thin => lo.val ≤ thin.layer.val ∧ thin.layer.val ≤ hi.val ∧
        (thin.layer.val = lo.val → cut ≤ thin.index))
      (q1213_mem_ascent_atoms data R lo hi cut) ?_
    intro first middle last firstIn lastIn lower upper
    change first.layer.val < middle.layer.val ∨
      (first.layer.val = middle.layer.val ∧ first.index ≤ middle.index) at lower
    change middle.layer.val < last.layer.val ∨
      (middle.layer.val = last.layer.val ∧ middle.index ≤ last.index) at upper
    omega
  · intro atom member
    exact (R.mem_survivors atom).mpr ((q1213_mem_ascent_atoms data R lo hi cut atom).mp member).1
  · intro atom member
    have bounds := (q1213_mem_ascent_atoms data R lo hi cut atom).mp member
    exact ⟨bounds.2.1, bounds.2.2.1⟩
  · intro atom member equal
    exact ((q1213_mem_ascent_atoms data R lo hi cut atom).mp member).2.2.2 equal
  · intro layer index above below _ bottom atom member
    obtain ⟨retained, thin⟩ := (R.mem_atomsAtThin ⟨layer, index⟩ atom).mp member
    apply (q1213_mem_ascent_atoms data R lo hi cut atom).mpr
    refine ⟨retained, ?_⟩
    change lo.val ≤ (R.thinLayer atom).layer.val ∧ (R.thinLayer atom).layer.val ≤ hi.val ∧
      ((R.thinLayer atom).layer.val = lo.val → cut ≤ (R.thinLayer atom).index)
    rw [thin]
    exact ⟨above, below, bottom⟩

end Boltzmann.HardSphere
