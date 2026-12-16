module

public import Boltzmann.Estimates.Prop1215OptionTwoComponentIsolation
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedBondRange

/-!
# Exact retained boundaries for the changing component choices

The actual fixed-output bond injection is onto exactly the original
intact bonds. Restrict it to boundary bonds to retain their exact count.
Distinct lower components have disjoint intact maximal segments, so
removing one cannot break a segment incident to any of the others.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- If the original boundary bonds remain intact in S, their exact
count is retained in the actual fixed output, with literal endpoint
regions and parallel bond identities preserved. -/
theorem q1215_actual_fixed_retained_boundary_count
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (S K Z : Finset data.incidence.Atom)
    (survives : ∀ e ∈ data.incidence.udBondsBetween hbond K Z, data.incidence.SegmentIntact S e.val) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let native := (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    (fixed.incidence.udBondsBetween native B W).card = (data.incidence.udBondsBetween hbond K Z).card := by
  classical
  intro fixed native atoms B W
  let M := data.incidence
  obtain ⟨bonds, parents, children, _literal, range⟩ :=
    p1218_actual_fixed_bond_embedding_range data wf regular hbond S
  have member_iff (b : fixed.incidence.BondEdge) :
      b ∈ fixed.incidence.udBondsBetween native B W ↔ bonds b ∈ M.udBondsBetween hbond K Z := by
    rw [fixed.incidence.ud_mem_udBondsBetween, M.ud_mem_udBondsBetween]
    have parentEq : (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b) := parents b
    have childEq : (atoms (native.childAtom b)).val = hbond.childAtom (bonds b) := children b
    simp only [B, W, Finset.mem_filter, Finset.mem_univ, true_and, parentEq, childEq]
  refine Finset.card_bij (fun b _ => bonds b) ?_ ?_ ?_
  · intro b member
    exact (member_iff b).mp member
  · intro b _ c _ equal
    exact bonds.injective equal
  · intro e member
    obtain ⟨b, equal⟩ := (range e).mpr (survives e member)
    exact ⟨b, (member_iff b).mpr (equal.symm ▸ member), equal⟩

/-- Cutting another lower component cannot break an intact segment at
a retained lower-component atom. This keeps all its boundary bonds. -/
theorem q1215_lower_component_segment_survives_other_cut
    {M : RawIncidence} (path : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {c d : M.BondComponent U.lower} (different : d ≠ c)
    {a : M.Atom} (member : a ∈ M.componentOfClass U.lower d)
    {e : M.Edge} (intact : M.SegmentIntact U.state e) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (U.state \ M.componentOfClass U.lower c) e := by
  intro b bSegment
  refine Finset.mem_sdiff.mpr ⟨intact bSegment, ?_⟩
  intro removed
  exact q1215_lower_components_segment_disjoint path noReverse different member removed intact onSegment bSegment

/-- A free cut of one current lower component leaves every other
component's exact boundary-to-upper count in the genuine fixed remainder.
Survival is derived from source fullness and segment isolation. -/
theorem q1215_option2_free_remainder_other_boundary_count
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (c d : data.incidence.BondComponent U.lower) (different : d ≠ c) :
    let S := U.state \ data.incidence.componentOfClass U.lower c
    let fixed := generalCutOutputData data wf Sᶜ false
    let native := (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ data.incidence.componentOfClass U.lower d)
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ U.upper)
    (fixed.incidence.udBondsBetween native B W).card =
      (data.incidence.udBondsBetween hbond (data.incidence.componentOfClass U.lower d) U.upper).card := by
  intro S fixed native atoms B W
  let M := data.incidence
  apply q1215_actual_fixed_retained_boundary_count data wf regular hbond S
    (M.componentOfClass U.lower d) U.upper
  intro e boundary
  have ends := M.r106_mem_segmentAtoms_of_parentVia (hbond.parentVia_endpoints e)
  have keep {a : M.Atom} (member : a ∈ M.componentOfClass U.lower d) (onSegment : a ∈ M.segmentAtoms e.val) :
      M.SegmentIntact S e.val := by
    have intact := M.r106_segmentIntact_of_isFullIn wf.linePathWellFormed wf.atomsHaveTwoTopPorts
      wf.atomsHaveTwoBottomPorts full (M.componentOfClass_subset U.lower d member) onSegment
    exact q1215_lower_component_segment_survives_other_cut wf.linePathWellFormed noReverse different
      member intact onSegment
  rcases (M.ud_mem_udBondsBetween hbond (M.componentOfClass U.lower d) U.upper e).mp boundary with forward | backward
  · exact keep forward.1 ends.1
  · exact keep backward.2 ends.2

end Boltzmann.HardSphere
