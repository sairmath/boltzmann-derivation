module

public import Boltzmann.Estimates.Prop1215ActualFixedFullRegionComponents
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeGCount

/-!
# Exact current free-decision counts under actual materialization

Count exactly the printed test: components whose boundary to the upper
region does not have cardinality one. Literal component equivalences and
boundary-bond bijections preserve this count in full fixed regions and
in convex free selections. No G equality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents

/-- The number of current lower components selected for the free branch
by the exact Option 2 boundary-cardinality test. -/
noncomputable def q1215OptionTwoFreeComponentNumber (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D Z : Finset M.Atom) : ℕ :=
  (Finset.univ.filter (fun c : M.BondComponent D =>
    (M.udBondsBetween hbond (M.componentOfClass D c) Z).card ≠ 1)).card

/-- A full retained lower region has the same free-decision count in
its actual fixed output, with the literal original upper labels. -/
theorem q1215_actual_fixed_full_free_decision_count
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S D Z : Finset data.incidence.Atom) (inside : D ⊆ S)
    (full : data.incidence.r106IsFullIn S D) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let native := (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ D)
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    q1215OptionTwoFreeComponentNumber fixed.incidence native B W =
      q1215OptionTwoFreeComponentNumber data.incidence hbond D Z := by
  intro fixed native atoms B W
  let M := data.incidence
  let equiv := q1215_actual_fixed_full_component_equiv data wf regular S D inside full
  have componentEq (c : fixed.incidence.BondComponent B) :
      fixed.incidence.componentOfClass B c =
        Finset.univ.filter (fun a => (atoms a).val ∈ M.componentOfClass D (equiv c)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_fixed_full_component_members data wf regular S D inside full c a
  have counts (c : fixed.incidence.BondComponent B) :
      (fixed.incidence.udBondsBetween native (fixed.incidence.componentOfClass B c) W).card =
        (M.udBondsBetween hbond (M.componentOfClass D (equiv c)) Z).card := by
    rw [componentEq c]
    apply q1215_actual_fixed_retained_boundary_count data wf regular hbond S
    intro e boundary
    apply M.segmentIntact_of_bondEdge_of_isFullIn hbond wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full
    rcases (M.ud_mem_udBondsBetween hbond (M.componentOfClass D (equiv c)) Z e).mp boundary with forward | backward
    · exact Or.inl (M.componentOfClass_subset D (equiv c) forward.1)
    · exact Or.inr (M.componentOfClass_subset D (equiv c) backward.2)
  unfold q1215OptionTwoFreeComponentNumber
  refine Finset.card_bij (fun c _ => equiv c) ?_ ?_ ?_
  · intro c member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← counts c]
    exact (Finset.mem_filter.mp member).2
  · intro c _ d _ equal
    exact equiv.injective equal
  · intro c member
    refine ⟨equiv.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, equiv.apply_symm_apply c⟩
    rw [counts, equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp member).2

/-- Parent-convex free materialization preserves the same exact current
boundary test for every component of a retained lower region. -/
theorem q1215_actual_free_convex_free_decision_count
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A D Z : Finset data.incidence.Atom) (insideD : D ⊆ A) (insideZ : Z ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ D)
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    q1215OptionTwoFreeComponentNumber free.incidence native B W =
      q1215OptionTwoFreeComponentNumber data.incidence hbond D Z := by
  intro free native atoms B W
  let M := data.incidence
  let equiv := q1215_actual_free_convex_component_equiv data wf A D insideD convex
  have componentEq (c : free.incidence.BondComponent B) :
      free.incidence.componentOfClass B c =
        Finset.univ.filter (fun a => (atoms a).val ∈ M.componentOfClass D (equiv c)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_free_convex_component_members data wf A D insideD convex c a
  have counts (c : free.incidence.BondComponent B) :
      (free.incidence.udBondsBetween native (free.incidence.componentOfClass B c) W).card =
        (M.udBondsBetween hbond (M.componentOfClass D (equiv c)) Z).card := by
    rw [componentEq c]
    exact q1215_actual_free_convex_boundary_count data wf hbond A (M.componentOfClass D (equiv c)) Z
      ((M.componentOfClass_subset D (equiv c)).trans insideD) insideZ convex
  unfold q1215OptionTwoFreeComponentNumber
  refine Finset.card_bij (fun c _ => equiv c) ?_ ?_ ?_
  · intro c member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← counts c]
    exact (Finset.mem_filter.mp member).2
  · intro c _ d _ equal
    exact equiv.injective equal
  · intro c member
    refine ⟨equiv.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, equiv.apply_symm_apply c⟩
    rw [counts, equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp member).2

end Boltzmann.HardSphere
