module

public import Boltzmann.Estimates.Prop1213OriginalBoundarySource

/-!
# Original u and S from the complete boundary domain

The same boundary family, including H0, supplies rhoPrime, the shifted
avoidance counts, selected lines and rhoSecond. A physical layer is still
an original AtomLayer. Positive inputs read the existing definitions
literally; H0 is never represented by a fictitious atom layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Original boundary lines avoiding the first j physical thin fibers. -/
noncomputable def q1213BoundaryAvoiding (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (j : ℕ) : Finset M.data.incidence.Line :=
  (q1213BoundaryLines M boundary).filter fun line =>
    ∀ k < j, ¬ M.data.incidence.LineIntersectsAtomSet (R.atomsAtThin ⟨one, k⟩) line

/-- The printed u*_(j-1), with u*_(-1) the same boundary's rhoPrime. -/
noncomputable def q1213BoundaryUShift (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (j : ℕ) : ℕ := (q1213BoundaryAvoiding M R boundary one j).card

/-- Original S: exactly the boundary lines first met at the chosen fiber. -/
noncomputable def q1213BoundaryLineSet (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (j : ℕ) : Finset M.data.incidence.Line :=
  (q1213BoundaryAvoiding M R boundary one j).filter fun line =>
    M.data.incidence.LineIntersectsAtomSet (R.atomsAtThin ⟨one, j⟩) line

/-- Positive boundaries have exactly the old physical readers. -/
theorem q1213_boundary_thin_positive_readers (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (below one : AtomLayer M.data.layers.bounds) (j : ℕ) :
    q1213BoundaryAvoiding M R (some below) one j = layerSelectionAvoiding M.data.layers R below one j ∧
    q1213BoundaryUShift M R (some below) one j = layerSelectionUShift M.data.layers R below one j ∧
    q1213BoundaryLineSet M R (some below) one j = definition1212LineSet M.data.layers R below one j := by
  exact ⟨rfl, rfl, rfl⟩

/-- At the start all original boundary lines remain, including H0. -/
theorem q1213_boundary_avoiding_zero (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds) :
    q1213BoundaryAvoiding M R boundary one 0 = q1213BoundaryLines M boundary ∧
    q1213BoundaryUShift M R boundary one 0 = q1213BoundaryCount M boundary := by
  have same : q1213BoundaryAvoiding M R boundary one 0 = q1213BoundaryLines M boundary := by
    apply Finset.filter_true_of_mem
    intro line _ k impossible
    omega
  exact ⟨same, congrArg Finset.card same⟩

/-- Additional actual fibers only remove lines from the avoiding set. -/
theorem q1213_boundary_avoiding_subset (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    {i j : ℕ} (ordered : i ≤ j) :
    q1213BoundaryAvoiding M R boundary one j ⊆ q1213BoundaryAvoiding M R boundary one i := by
  intro line member
  obtain ⟨initial, avoids⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨initial, fun k small => avoids k (lt_of_lt_of_le small ordered)⟩

/-- The difference defining rhoSecond is exactly |S|, without truncated
subtraction or an assumed selected-line count. -/
theorem q1213_boundary_lineSet_card_add (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (j : ℕ) :
    (q1213BoundaryLineSet M R boundary one j).card + q1213BoundaryUShift M R boundary one (j + 1) =
      q1213BoundaryUShift M R boundary one j := by
  classical
  have next : (q1213BoundaryAvoiding M R boundary one j).filter
      (fun line => ¬ M.data.incidence.LineIntersectsAtomSet (R.atomsAtThin ⟨one, j⟩) line) =
      q1213BoundaryAvoiding M R boundary one (j + 1) := by
    ext line
    simp only [q1213BoundaryAvoiding, Finset.mem_filter]
    constructor
    · rintro ⟨⟨initial, earlier⟩, last⟩
      refine ⟨initial, ?_⟩
      intro k small
      rcases Nat.lt_succ_iff_lt_or_eq.mp small with smaller | rfl
      · exact earlier k smaller
      · exact last
    · rintro ⟨initial, avoids⟩
      exact ⟨⟨initial, fun k small => avoids k (by omega)⟩, avoids j (by omega)⟩
  have split := Finset.card_filter_add_card_filter_not
    (s := q1213BoundaryAvoiding M R boundary one j)
    (p := fun line => M.data.incidence.LineIntersectsAtomSet (R.atomsAtThin ⟨one, j⟩) line)
  rw [next] at split
  exact split

/-- All selected lines belong to the same original boundary, and their
actual count is at most that boundary's rhoPrime. -/
theorem q1213_boundary_lineSet_subset (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (j : ℕ) :
    q1213BoundaryLineSet M R boundary one j ⊆ q1213BoundaryLines M boundary ∧
    (q1213BoundaryLineSet M R boundary one j).card ≤ q1213BoundaryCount M boundary := by
  have subset : q1213BoundaryLineSet M R boundary one j ⊆ q1213BoundaryLines M boundary :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  exact ⟨subset, Finset.card_le_card subset⟩

end Boltzmann.HardSphere
