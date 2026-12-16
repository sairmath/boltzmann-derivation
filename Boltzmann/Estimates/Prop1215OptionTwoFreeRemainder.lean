module

public import Boltzmann.Estimates.Prop1215OptionTwoComponentIsolation
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedUDGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpper

/-!
# The actual remainder after cutting one lower component as free

Deleting an entire lower component preserves fullness of the other lower
components by their proved maximal-segment isolation. Construct the exact
fixed output and its literal remaining partition; transport the lower
forest, fullness, direction and upper UP guard to that actual output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

variable {M : RawIncidence}

/-- Removing one whole lower component preserves the full degrees of
all other lower atoms in the literal current retained state. -/
theorem q1215_lower_full_after_component_cut
    (path : M.LinePathWellFormed) (regular : M.IsRegular) (U : M.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (full : M.r106IsFullIn U.state U.lower) (c : M.BondComponent U.lower) :
    let after := U.afterFreeCut (M.componentOfClass U.lower c)
    M.r106IsFullIn after.state after.lower := by
  classical
  intro after a member
  obtain ⟨aLower, aState⟩ := Finset.mem_inter.mp member
  have survives := (Finset.mem_sdiff.mp aState).2
  let d := M.atomBondComponent U.lower ⟨a, aLower⟩
  have aComponent : a ∈ M.componentOfClass U.lower d :=
    (M.mem_componentOfClass U.lower d a).mpr ⟨aLower, rfl⟩
  have different : d ≠ c := fun equal => survives (equal ▸ aComponent)
  exact (q1215_lower_component_degree_after_other_components path regular noReverse d
    (M.componentOfClass U.lower c) (M.componentOfClass_subset U.lower c)
    (M.def128_disjoint_componentOfClass U.lower different) aComponent).trans (full a aLower)

/-- The genuine retained output after one lower component is cut as free
keeps the remaining lower forest full, its one-way interface, and the
upper no-C-top condition needed by the eventual UP execution. -/
theorem q1215_option2_actual_free_component_remainder
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn hbond U.lower)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (c : data.incidence.BondComponent U.lower) :
    let after := U.afterFreeCut (data.incidence.componentOfClass U.lower c)
    let fixed := generalCutOutputData data wf after.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf after.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf after
    W.state = Finset.univ ∧ fixed.incidence.IsForestIn native W.lower ∧
      fixed.incidence.r106IsFullIn W.state W.lower ∧
      (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ fixed.incidence.Parent a b) ∧
      fixed.incidence.NoCTopFixedEndIn W.state W.upper := by
  classical
  intro after fixed native W
  let M := data.incidence
  let F := fixed.incidence
  let atoms := generalCutOutputAtomEquiv data wf after.stateᶜ false
  let ports := generalCutOutputPortEquiv data wf after.stateᶜ false
  have afterFull := q1215_lower_full_after_component_cut wf.linePathWellFormed regular U noReverse full c
  have afterForest : M.IsForestIn hbond after.lower := by
    have monotone := M.def128_recollisionNumber_subset_le hbond
      (show after.lower ⊆ U.lower from Finset.inter_subset_left)
    have nonnegative := M.recollisionNumber_nonneg hbond after.lower
    change M.recollisionNumber hbond U.lower = 0 at forest
    unfold IsForestIn
    omega
  have lower (a : F.Atom) : a ∈ W.lower ↔ (atoms a).val ∈ after.lower := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ after.lower) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have upper (a : F.Atom) : a ∈ W.upper ↔ (atoms a).val ∈ after.upper := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ after.upper) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have degree (a : F.Atom) : F.degreeIn W.state a = M.degreeIn after.state (atoms a).val := by
    change F.degreeIn Finset.univ a = M.degreeIn after.state (atoms a).val
    have law := p1218_actual_fixed_degree_sdiff data wf regular after.state ∅ a (Finset.notMem_empty _)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  refine ⟨rfl, p1218_actual_fixed_forest data wf regular hbond after.state after.lower afterForest,
    fun a member => (degree a).trans (afterFull _ ((lower a).mp member)), ?_, ?_⟩
  · intro a low b high parent
    obtain ⟨e, _intact, via⟩ :=
      (p1218_actual_fixed_parent_intact_iff data wf regular hbond after.state a b).mp parent
    exact noReverse _ (Finset.mem_inter.mp ((lower a).mp low)).1
      _ (Finset.mem_inter.mp ((upper b).mp high)).1 ⟨e, via⟩
  · have sourceNoTop := p1218_noTop_after_lower_cut wf.linePathWellFormed noReverse noTop
      (M.componentOfClass_subset U.lower c)
    obtain ⟨kind, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf after.stateᶜ false
    intro p member pKind pSide fixedPort
    have inUpper : M.portAtom (ports p).val ∈ U.upper := by
      rw [owner]
      exact (Finset.mem_inter.mp ((upper _).mp member)).1
    have isC : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have law := p1218_actual_fixed_cPort_fixed_sdiff_iff data wf after.state ∅ p (Finset.notMem_empty _) isC
    have original : M.portForm after.state (ports p).val = .nonemptyEnd .fixed := by
      apply (show F.portForm W.state p = .nonemptyEnd .fixed ↔ _ from ?_).mp fixedPort
      change F.portForm Finset.univ p = .nonemptyEnd .fixed ↔ _
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
    exact sourceNoTop (ports p).val inUpper isC ((sides p).symm.trans pSide) original

end Boltzmann.HardSphere
