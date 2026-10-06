module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeBoundaryCount
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeIsolatedFamily

/-!
# Definition 12.14 G is unchanged by actual convex free materialization

The literal component equivalence identifies each lower component with
its original atom preimage. Exact boundary-bond counts preserve both the
attachment-existence predicate and the at-least-two predicate of G. The
component equivalence therefore restricts to a bijection of the counted
families. No native G estimate or component correspondence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The exact G-counted component family has the same cardinality in the
actual convex free output and the original retained source regions. -/
theorem q1215_actual_free_convex_G_count
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A D W Z : Finset data.incidence.Atom) (insideD : D ⊆ A) (insideW : W ⊆ A) (insideZ : Z ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ D)
    let U := Finset.univ.filter (fun a => (atoms a).val ∈ W)
    let V := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    free.incidence.definition1214G native B U V = data.incidence.definition1214G hbond D W Z := by
  intro free native atoms B U V
  let M := data.incidence
  let equiv := q1215_actual_free_convex_component_equiv data wf A D insideD convex
  have componentEq (c : free.incidence.BondComponent B) :
      free.incidence.componentOfClass B c =
        Finset.univ.filter (fun a => (atoms a).val ∈ M.componentOfClass D (equiv c)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_free_convex_component_members data wf A D insideD convex c a
  have counts (c : free.incidence.BondComponent B) (K : Finset M.Atom) (inside : K ⊆ A) :
      (free.incidence.udBondsBetween native (free.incidence.componentOfClass B c)
        (Finset.univ.filter (fun a => (atoms a).val ∈ K))).card =
        (M.udBondsBetween hbond (M.componentOfClass D (equiv c)) K).card := by
    rw [componentEq c]
    exact q1215_actual_free_convex_boundary_count data wf hbond A (M.componentOfClass D (equiv c)) K
      ((M.componentOfClass_subset D (equiv c)).trans insideD) inside convex
  have predicate (c : free.incidence.BondComponent B) :
      ((free.incidence.udBondsBetween native (free.incidence.componentOfClass B c) U).Nonempty ∧
        2 ≤ (free.incidence.udBondsBetween native (free.incidence.componentOfClass B c) V).card) ↔
      ((M.udBondsBetween hbond (M.componentOfClass D (equiv c)) W).Nonempty ∧
        2 ≤ (M.udBondsBetween hbond (M.componentOfClass D (equiv c)) Z).card) := by
    rw [← Finset.card_pos, ← Finset.card_pos]
    exact and_congr (by rw [counts c W insideW]) (by rw [counts c Z insideZ])
  unfold definition1214G
  refine Finset.card_bij (fun c _ => equiv c) ?_ ?_ ?_
  · intro c member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (predicate c).mp (Finset.mem_filter.mp member).2⟩
  · intro c _ d _ equal
    exact equiv.injective equal
  · intro c member
    refine ⟨equiv.symm c, ?_, equiv.apply_symm_apply c⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (predicate (equiv.symm c)).mpr ?_⟩
    simpa only [equiv.apply_symm_apply] using (Finset.mem_filter.mp member).2

end Boltzmann.Molecule.RawIncidence
