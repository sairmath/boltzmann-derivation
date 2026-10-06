module

public import Boltzmann.Molecule.Cutting.Prop1215ThreeB
public import Boltzmann.Molecule.Cutting.Remark106

/-!
# Actual Option 1 full-upper bound without global no-splitting

Proposition 12.15(3b), printed page 148, only needs that distinct full
surviving upper components cannot descend from the same original upper
component. It does not require every surviving pair in that original
component to remain connected. Fullness supplies the required weaker fact:
removing an adjacent original atom would create a fixed port at a degree-four
atom. Following an original base path therefore stays in the same full
upper component. The actual Option 1 upper set contains every surviving
base atom. The existing attachment-to-anchor theorem supplies its anchors
from the explicit surviving Y-attachment premise.

This removes the global hsplit premise of the existing quantitative source
endpoint. It retains the actual surviving Y-attachment premise and the
structural inputs of the SAME opt1UDMolecule. It neither proves that
attachment/survival nor equates refinement survivors with the original
whole molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence} {hbond : M.BondOrientationWellFormed}

/-- Along an original base path, membership in a full current upper
component is constant. Only surviving base atoms must belong to upper. -/
theorem q1215_fullUp_component_constant_on_base
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (U : M.UDMolecule hbond)
    {base : Finset M.Atom} (keep : U.carrier ∩ base ⊆ U.up)
    {c : M.BondComponent U.up} (full : U.IsFullUpComponent c)
    {a b : M.AtomIn base} (connected : M.SameBondComponentWithin base a b) :
    (a.1 ∈ M.componentOfClass U.up c ↔ b.1 ∈ M.componentOfClass U.up c) := by
  have step {x y : M.Atom} (hx : x ∈ M.componentOfClass U.up c)
      (hyBase : y ∈ base) (adjacent : M.BondAdjacent x y) :
      y ∈ M.componentOfClass U.up c := by
    have hyCarrier : y ∈ U.carrier := by
      by_contra removed
      exact M.r106_not_isFullIn_of_fixedPortsIn_nonempty htop hbottom hx
        (M.r106_fixedPortsIn_nonempty_of_bondAdjacent hpath adjacent removed) full
    have hyUp : y ∈ U.up := keep (Finset.mem_inter.mpr ⟨hyCarrier, hyBase⟩)
    obtain ⟨hxUp, hxClass⟩ := (M.mem_componentOfClass U.up c x).mp hx
    apply (M.mem_componentOfClass U.up c y).mpr
    refine ⟨hyUp, ?_⟩
    have same : M.SameBondComponentWithin U.up ⟨y, hyUp⟩ ⟨x, hxUp⟩ :=
      Relation.EqvGen.rel _ _ (M.bondAdjacent_symm adjacent)
    exact ((M.bondComponentMk_eq_iff U.up _ _).mpr same).trans hxClass
  induction connected with
  | rel x y adjacent =>
      exact ⟨fun hx => step hx y.2 adjacent,
        fun hy => step hy x.2 (M.bondAdjacent_symm adjacent)⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Full upper components inject into their original base components.
Non-full components may split: no global no-splitting premise is imposed. -/
theorem q1215_fullUpComponentNumber_le_of_base_survival
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (U : M.UDMolecule hbond)
    {base : Finset M.Atom} (keep : U.carrier ∩ base ⊆ U.up)
    (meets : ∀ c : M.BondComponent U.up, U.IsFullUpComponent c →
      ∃ a ∈ base, a ∈ M.componentOfClass U.up c) :
    U.fullUpComponentNumber ≤ M.bondComponentNumber base := by
  classical
  unfold UDMolecule.fullUpComponentNumber
  refine M.tb15Card_le_bondComponentNumber _ ?_ ?_
  · intro c selected
    exact meets c (Finset.mem_filter.mp selected).2
  · intro c₁ selected c₂ _ a₁ a₂ h₁ h₂ hm₁ hm₂ connected
    have shared : a₂ ∈ M.componentOfClass U.up c₁ :=
      (q1215_fullUp_component_constant_on_base hpath htop hbottom U keep
        (Finset.mem_filter.mp selected).2 connected).mp hm₁
    obtain ⟨_, class₁⟩ := (M.mem_componentOfClass U.up c₁ a₂).mp shared
    obtain ⟨_, class₂⟩ := (M.mem_componentOfClass U.up c₂ a₂).mp hm₂
    exact class₁.symm.trans class₂

/-- The actual Option 1 full-upper source bound from Proposition 12.13
and explicit surviving Y-attachment, without hsplit or hclaim. -/
theorem q1215_opt1FullUpComponentBound
    (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (hs : st.stage = .finished)
    (hforestU : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond C.Ycomp)
    (hforestD : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond
      (st.remaining ∩ C.Ycomp)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond
      (C.addedPart st.remaining)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        st.remaining ∩ C.Ycomp))
    {gamma : ℕ} {K : LayerSelectionConstants}
    {sel : Definition1212 C.layers C.hbond C.refinement gamma K}
    (h1213 : Proposition1213Bounds sel) (hzeta : C.zetaU = sel.upper.zetaU)
    (hY : M.tb15YAttachment C st.remaining) :
    (opt1UDMolecule M htop hbottom hgeom hinv hmono hs hforestU hforestY
      hforestD huniqY huniqA).FullUpComponentBound K.cFive (sel.rhoThird : ℝ) := by
  let U := opt1UDMolecule M htop hbottom hgeom hinv hmono hs hforestU hforestY
    hforestD huniqY huniqA
  have carrier : U.carrier = st.remaining :=
    opt1_udMolecule_carrier M htop hbottom hgeom hinv hmono hs hforestU hforestY
      hforestD huniqY huniqA
  have keep : U.carrier ∩ C.refinement.atomsAtThin C.zetaU ⊆ U.up := by
    intro a member
    obtain ⟨survives, base⟩ := Finset.mem_inter.mp member
    apply M.tb15Inter_upTarget_subset_upSet C st.remaining
    exact Finset.mem_inter.mpr ⟨carrier ▸ survives, Finset.mem_union_left _ base⟩
  have count : U.fullUpComponentNumber ≤
      M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) :=
    q1215_fullUpComponentNumber_le_of_base_survival hpath htop hbottom U keep
      (fun c _ => M.tb15Option1MeetsBase hY c)
  have sourceBound :
      (M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) : ℝ) ≤
        10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    rw [hzeta]
    exact h1213.components_at_zetaU
  exact (Nat.cast_le.mpr count).trans sourceBound

end Boltzmann.Molecule.RawIncidence
