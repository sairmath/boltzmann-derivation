module

public import Boltzmann.Estimates.Prop1213OriginalBoundaryThinCounts

/-!
# The genuine first-physical-layer branch retains all lower thin fibers

When ellOne=1, every selected H0 line first meets that layer at the chosen
thin index. Thus those lines meet no atom below the chosen thin layer,
and their T(p), and consequently the literal Y, are empty. The entire
physical M1 is not declared empty: the lower region is exactly the union
of its earlier original thin fibers, including index zero when present.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem thin_below_first {M : LabeledMolecule} (R : M.data.layers.Refinement)
    (lower : M.data.layers.bounds.ellLo = 1) (one : AtomLayer M.data.layers.bounds)
    (first : one.val = 1) (j : ℕ) (atom : M.data.incidence.Atom)
    (below : (R.thinLayer atom).Lt ⟨one, j⟩) :
    (M.data.layers.atomLayer atom).val = one.val ∧ R.index atom < j := by
  have low := AtomLayer.lower_le (M.data.layers.atomLayer atom)
  change (M.data.layers.atomLayer atom).val < one.val ∨
    ((M.data.layers.atomLayer atom).val = one.val ∧ R.index atom < j) at below
  omega

/-- The original lower region consists of exactly the earlier M1 fibers.
This preserves the index-zero fiber rather than silently removing it. -/
theorem q1217_original_first_lower_fibers (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (lower : M.data.layers.bounds.ellLo = 1) (one : AtomLayer M.data.layers.bounds)
    (first : one.val = 1) (j : ℕ) :
    R.atomsThinIio ⟨one, j⟩ = (Finset.range j).biUnion (fun k => R.atomsAtThin ⟨one, k⟩) := by
  classical
  ext atom
  rw [R.mem_atomsThinIio, Finset.mem_biUnion]
  constructor
  · rintro ⟨alive, below⟩
    obtain ⟨same, small⟩ := thin_below_first R lower one first j atom below
    refine ⟨R.index atom, Finset.mem_range.mpr small, ?_⟩
    rw [R.mem_atomsAtThin, ThinLayer.ext_iff']
    exact ⟨alive, same, rfl⟩
  · rintro ⟨k, bounded, member⟩
    rw [R.mem_atomsAtThin, ThinLayer.ext_iff'] at member
    refine ⟨member.1, Or.inr ⟨member.2.1, ?_⟩⟩
    have small := Finset.mem_range.mp bounded
    change R.index atom < j
    have same : R.index atom = k := member.2.2
    omega

/-- The paper's empty T(p) assertion concerns selected H0 lines, not
emptiness of M1 or of its lower thin fibers. -/
theorem q1217_original_first_selected_no_lower (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (lower : M.data.layers.bounds.ellLo = 1) (one : AtomLayer M.data.layers.bounds)
    (first : one.val = 1) (j : ℕ) (line : M.data.incidence.Line)
    (selected : line ∈ q1213BoundaryLineSet M R none one j) :
    ¬ M.data.incidence.LineIntersectsAtomSet (R.atomsThinIio ⟨one, j⟩) line := by
  obtain ⟨avoiding, _⟩ := Finset.mem_filter.mp selected
  obtain ⟨_, avoids⟩ := Finset.mem_filter.mp avoiding
  rintro ⟨atom, inside, onLine⟩
  rw [q1217_original_first_lower_fibers M R lower one first j, Finset.mem_biUnion] at inside
  obtain ⟨k, bounded, member⟩ := inside
  exact avoids k (Finset.mem_range.mp bounded) ⟨atom, member, onLine⟩

/-- Literal Definition 12.13 Y is empty in the genuine first-layer
branch, because none of its selected H0 lines meets the lower region. -/
theorem q1217_original_first_Y_empty (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (lower : M.data.layers.bounds.ellLo = 1) (one : AtomLayer M.data.layers.bounds)
    (first : one.val = 1) (j : ℕ) :
    proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M none)
      (q1213BoundaryLineSet M R none one j) none ⟨one, j⟩ = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro atom member
  rw [proposition1213Y, Finset.mem_biUnion] at member
  obtain ⟨component, chosen, _⟩ := member
  obtain ⟨⟨line, selected, unique⟩, _⟩ := (Finset.mem_filter.mp chosen).2
  have onLine : M.data.incidence.LineIntersectsAtomSet
      (M.data.incidence.componentOfClass (layerSelectionMiddle R none ⟨one, j⟩) component) line := by
    have belongs := Finset.mem_singleton_self line
    rw [← unique] at belongs
    exact (Finset.mem_filter.mp belongs).2
  obtain ⟨witness, inside, on⟩ := onLine
  exact q1217_original_first_selected_no_lower M R lower one first j line selected
    ⟨witness, M.data.incidence.componentOfClass_subset _ component inside, on⟩

end Boltzmann.HardSphere
