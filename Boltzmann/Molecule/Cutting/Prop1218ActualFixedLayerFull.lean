module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents

/-!
# Full-layer budgets of the actual retained molecule

A full native layer component decodes to a full original post-cut component.
Such a component is already an ambient component, so different full native
components map injectively to the source full-component quotient. Fullness
is always measured in the entire retained state, not in the isolated layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Literal decoding injects actual full layer components into original
full components measured in the same retained state. -/
theorem p1218_actual_fixed_full_layer_count_le
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S L : Finset data.incidence.Atom) (inside : L ⊆ S) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ L)
    Nat.card {c : fixed.incidence.BondComponent B //
      fixed.incidence.r106IsFullIn Finset.univ (fixed.incidence.componentOfClass B c)} ≤
    Nat.card {c : data.incidence.BondComponent L //
      data.incidence.r106IsFullIn S (data.incidence.componentOfClass L c)} := by
  classical
  intro fixed atoms B
  let M := data.incidence
  let N := fixed.incidence
  let equiv := p1218_actual_fixed_atomIn_equiv data wf S L inside
  let source := {c : N.BondComponent B // N.r106IsFullIn Finset.univ (N.componentOfClass B c)}
  let target := {c : M.BondComponent L // M.r106IsFullIn S (M.componentOfClass L c)}
  let representative (c : source) : N.AtomIn B := Quotient.out c.val
  have rep_eq (c : source) : N.atomBondComponent B (representative c) = c.val := Quotient.out_eq c.val
  let original (c : source) : M.BondComponent L := M.atomBondComponent L (equiv (representative c))
  have degree (a : N.Atom) : N.degreeIn Finset.univ a = M.degreeIn S (atoms a).val := by
    have law := p1218_actual_fixed_degree_sdiff data wf regular S ∅ a (Finset.notMem_empty _)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  have postFull (c : source) : M.r106IsFullIn S
      (M.postCutComponentOfAtomIn S L (equiv (representative c))) := by
    intro a member
    obtain ⟨aL, path⟩ := (M.mem_postCutComponentOfAtomIn S L (equiv (representative c)) a).mp member
    let native : N.AtomIn B := equiv.symm ⟨a, aL⟩
    have decoded : equiv native = ⟨a, aL⟩ := equiv.apply_symm_apply _
    have connected : N.SameBondComponentWithin B native (representative c) := by
      apply (p1218_actual_fixed_postCut_component_iff data wf regular hbond S L inside native (representative c)).mpr
      change M.PostCutSameComponentWithin S L (equiv native) (equiv (representative c))
      rw [decoded]
      exact path
    have nativeMember : native.val ∈ N.componentOfClass B c.val := by
      have member := (N.mem_componentOfAtomIn B (representative c) native.val).mpr ⟨native.property, connected⟩
      simpa only [componentOfAtomIn, rep_eq] using member
    have decodeValue : (atoms native.val).val = a := congrArg Subtype.val decoded
    rw [← decodeValue, ← degree]
    exact c.property native.val nativeMember
  have componentEq (c : source) :
      M.postCutComponentOfAtomIn S L (equiv (representative c)) = M.componentOfClass L (original c) :=
    p1218_postCutComponent_eq_of_postCutFull wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts (postFull c)
  have full (c : source) : M.r106IsFullIn S (M.componentOfClass L (original c)) := by
    rw [← componentEq c]
    exact postFull c
  let f : source → target := fun c => ⟨original c, full c⟩
  apply Nat.card_le_card_of_injective f
  intro c d equal
  have oldEqual : original c = original d := congrArg Subtype.val equal
  have member : (equiv (representative c)).val ∈ M.componentOfClass L (original d) := by
    rw [← oldEqual]
    exact M.mem_componentOfAtomIn_self L (equiv (representative c))
  rw [← componentEq d] at member
  have path := ((M.mem_postCutComponentOfAtomIn S L (equiv (representative d)) _).mp member).2
  have connected : N.SameBondComponentWithin B (representative c) (representative d) :=
    (p1218_actual_fixed_postCut_component_iff data wf regular hbond S L inside _ _).mpr path
  have classes := (N.bondComponentMk_eq_iff B (representative c) (representative d)).mpr connected
  apply Subtype.ext
  exact (rep_eq c).symm.trans (classes.trans (rep_eq d))

/-- The actual retained upper-layer full-component budget cannot exceed
the source budget in the current cut state. -/
theorem p1218_actual_fixed_full_upper_le
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    fixed.incidence.proposition1217FullComponentNumber W ≤ data.incidence.proposition1217FullComponentNumber U :=
  p1218_actual_fixed_full_layer_count_le data wf regular hbond U.state U.upper
    (proposition1217_upper_subset_state U)

end Boltzmann.Molecule.RawIncidence
