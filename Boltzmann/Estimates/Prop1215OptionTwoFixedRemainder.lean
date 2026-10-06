module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeForest

/-!
# The actual free remainder after a one-boundary fixed cut

Transport just the invariants needed by the next Option 2 component cut:
the lower forest, full lower degrees, one-way interface and upper UP guard.
The upper carrier is not assumed to be a forest. The output and its
partition are the actual general-cut free complement with literal labels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The actual free complement of a unique-boundary fixed cut preserves
the lower and upper local invariants, without an upper-forest premise. -/
theorem q1215_option2_actual_fixed_cut_remainder
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn hbond U.lower)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (A : Finset data.incidence.Atom) (e : data.incidence.BondEdge)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    W.state = Finset.univ ∧ free.incidence.IsForestIn native W.lower ∧
      free.incidence.r106IsFullIn W.state W.lower ∧
      (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ free.incidence.Parent a b) ∧
      free.incidence.NoCTopFixedEndIn W.state W.upper := by
  classical
  intro free native W
  let M := data.incidence
  let F := free.incidence
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  let ports := generalCutOutputPortEquiv data wf Aᶜ true
  have lower (a : F.Atom) : a ∈ W.lower ↔ (atoms a).val ∈ U.lower := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ U.lower) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have upper (a : F.Atom) : a ∈ W.upper ↔ (atoms a).val ∈ U.upper := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ U.upper) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have degree (a : F.Atom) : F.degreeIn W.state a = M.degreeIn U.state (atoms a).val := by
    have law := p1218_actual_free_output_degree_sdiff data wf Aᶜ ∅ (Finset.empty_subset _) a
    rw [whole]
    change F.degreeIn Finset.univ a = M.degreeIn Finset.univ (atoms a).val
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  have lowerPath {a b : M.Atom} (path : Relation.TransGen M.Parent a b) : a ∈ U.lower → b ∈ U.lower := by
    induction path with
    | single parent =>
        intro member
        exact p1218_lower_of_parent_in_state noReverse member (by rw [whole]; exact Finset.mem_univ _) parent
    | tail _ parent ih =>
        intro member
        exact p1218_lower_of_parent_in_state noReverse (ih member) (by rw [whole]; exact Finset.mem_univ _) parent
  refine ⟨rfl, p1218_stageFour_free_forest data wf hbond A boundary U.lower forest,
    fun a member => (degree a).trans (full _ ((lower a).mp member)), ?_, ?_⟩
  · intro a low b high parent
    exact Finset.disjoint_left.mp U.disjoint_parts ((upper b).mp high)
      (lowerPath (p1218_actual_output_parent_original_path data wf Aᶜ true a b parent) ((lower a).mp low))
  · obtain ⟨kind, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Aᶜ true
    intro p member pKind pSide fixedPort
    have inUpper : M.portAtom (ports p).val ∈ U.upper := by
      rw [owner]
      exact (upper _).mp member
    have isC : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have law := p1218_actual_free_output_fixed_sdiff_iff data wf Aᶜ ∅ (Finset.empty_subset _) p
    have original : M.portForm U.state (ports p).val = .nonemptyEnd .fixed := by
      rw [whole]
      apply (show F.portForm W.state p = .nonemptyEnd .fixed ↔ _ from ?_).mp fixedPort
      change F.portForm Finset.univ p = .nonemptyEnd .fixed ↔ _
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
    exact noTop (ports p).val inUpper isC ((sides p).symm.trans pSide) original

end Boltzmann.HardSphere
