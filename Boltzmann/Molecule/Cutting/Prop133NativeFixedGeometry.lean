module

public import Boltzmann.Molecule.Cutting.Prop133ActualComponentGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents

/-!
# Native fixed-output geometry for the original component DOWN

The actual retained general-cut output has the displayed state's literal
surviving bonds, degrees and C-port fixed predicate. Use these proved
correspondences to supply native connectivity, lower MONO and the exact
source degree-three cardinality, without changing any atom or source mark.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Actual surviving paths on S make its native retained output connected. -/
theorem p133_actual_fixed_ovConnected
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom)
    (connected : ∀ a b : data.incidence.AtomIn S,
      data.incidence.PostCutSameComponentWithin S S a b) :
    (generalCutOutputData data wf Sᶜ false).incidence.IsOvConnected Finset.univ := by
  classical
  let F := generalCutOutputData data wf Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let B := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ S)
  let equiv := p1218_actual_fixed_atomIn_equiv data wf S S (Finset.Subset.refl S)
  have all (a : F.incidence.Atom) : a ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (atoms a).property⟩
  have lift (a b : F.incidence.AtomIn B) (same : F.incidence.SameBondComponentWithin B a b) :
      F.incidence.OvConnected a.val b.val := by
    induction same with
    | rel a b adjacent =>
        exact F.incidence.ovConnected_of_ovAdjacent
          (F.incidence.ovAdjacent_of_bondAdjacent adjacent)
    | refl a => exact F.incidence.ovConnected_refl a.val
    | symm _ _ _ ih => exact F.incidence.ovConnected_symm ih
    | trans _ _ _ _ _ first last => exact F.incidence.ovConnected_trans first last
  intro a _ b _
  apply lift ⟨a, all a⟩ ⟨b, all b⟩
  exact (p1218_actual_fixed_postCut_component_iff data wf regular wf.linePathWellFormed.bondOrientation
    S S (Finset.Subset.refl S) _ _).mpr (connected (equiv ⟨a, all a⟩) (equiv ⟨b, all b⟩))

/-- The actual retained output inherits lower MONO from the displayed
state through literal C-port owners, sides and fixed forms. -/
theorem p133_actual_fixed_noBottom
    (data : MoleculeData) (wf : data.WellFormed) (S : Finset data.incidence.Atom)
    (noBottom : data.incidence.NoCBottomFixedEndIn S S) :
    (generalCutOutputData data wf Sᶜ false).incidence.NoCBottomFixedEnd := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wf Sᶜ false
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  obtain ⟨kind, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  intro p pKind pSide fixed
  have member : M.portAtom (ports p).val ∈ S := by simpa using (ports p).property
  have isC : M.atomKind (M.portAtom (ports p).val) = .C := by
    rw [owner, ← kind]
    exact pKind
  have law := p1218_actual_fixed_cPort_fixed_sdiff_iff data wf S ∅ p (Finset.notMem_empty _) isC
  have same : F.incidence.portForm Finset.univ p = .nonemptyEnd .fixed ↔
      M.portForm S (ports p).val = .nonemptyEnd .fixed := by
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  have current : F.incidence.portForm Finset.univ p = .nonemptyEnd .fixed :=
    (F.incidence.portForm_univ p).trans fixed
  exact noBottom (ports p).val member isC ((sides p).symm.trans pSide) (same.mp current)

/-- Native degree-three atoms are exactly the original state's retained
degree-three atoms, with an explicit literal-atom finite bijection. -/
theorem p133_actual_fixed_degreeThree_card
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    ((generalCutOutputData data wf Sᶜ false).incidence.degreeThreeAtoms Finset.univ).card =
      (data.incidence.degreeThreeAtoms S).card := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wf Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  have retained (a : F.incidence.Atom) : (atoms a).val ∈ S := by simpa using (atoms a).property
  have degree (a : F.incidence.Atom) : F.incidence.degreeIn Finset.univ a = M.degreeIn S (atoms a).val := by
    have law := p1218_actual_fixed_degree_sdiff data wf regular S ∅ a (Finset.notMem_empty _)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  refine Finset.card_bij (fun a _ => (atoms a).val) ?_ ?_ ?_
  · intro a member
    exact Finset.mem_filter.mpr ⟨retained a, (degree a).symm.trans (Finset.mem_filter.mp member).2⟩
  · intro a _ b _ equal
    exact atoms.injective (Subtype.ext equal)
  · intro a member
    obtain ⟨alive, three⟩ := Finset.mem_filter.mp member
    have selected : decide (a ∈ Sᶜ) = false := by simp only [Finset.mem_compl, alive, not_true_eq_false, decide_false]
    let b := atoms.symm ⟨a, selected⟩
    have decoded : (atoms b).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, decoded⟩
    rw [degree, decoded]
    exact three

end Boltzmann.Molecule.RawIncidence
