module

public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceYAttachment

/-!
# Full upper components inject into original thin-U components

Each upper component meets the original upper thin layer through the
proved current Y attachment. A full upper component absorbs every adjacent
original upper-layer atom: deleting one would create a fixed port, and a
retained upper-layer atom belongs to the upper set. Thus an entire original
upper-layer component meeting a full upper component stays in that same
component. The anchor map is injective on full components; no global
no-splitting condition for non-full components is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

private theorem full_component_captures_base_path
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup) (S : Finset M.Atom) (c : M.BondComponent (C.upSet S))
    (full : M.r106IsFullIn S (M.componentOfClass (C.upSet S) c))
    {a b : M.AtomIn (C.refinement.atomsAtThin C.zetaU)}
    (connected : M.SameBondComponentWithin (C.refinement.atomsAtThin C.zetaU) a b)
    (member : a.val ∈ M.componentOfClass (C.upSet S) c) :
    b.val ∈ M.componentOfClass (C.upSet S) c := by
  have adjacent {x y : M.AtomIn (C.refinement.atomsAtThin C.zetaU)}
      (edge : M.BondAdjacent x.val y.val) (inside : x.val ∈ M.componentOfClass (C.upSet S) c) :
      y.val ∈ M.componentOfClass (C.upSet S) c := by
    have alive : y.val ∈ S := by
      by_contra absent
      exact M.r106_not_isFullIn_of_fixedPortsIn_nonempty top bottom inside
        (M.r106_fixedPortsIn_nonempty_of_bondAdjacent path edge absent) full
    have upper : y.val ∈ C.upSet S := M.tb15Inter_upTarget_subset_upSet C S
      (Finset.mem_inter.mpr ⟨alive, Finset.mem_union_left _ y.property⟩)
    obtain ⟨xUp, xClass⟩ := (M.mem_componentOfClass (C.upSet S) c x.val).mp inside
    have same : M.SameBondComponentWithin (C.upSet S) ⟨y.val, upper⟩ ⟨x.val, xUp⟩ :=
      Relation.EqvGen.rel _ _ (M.bondAdjacent_symm edge)
    exact (M.mem_componentOfClass (C.upSet S) c y.val).mpr
      ⟨upper, ((M.bondComponentMk_eq_iff (C.upSet S) _ _).mpr same).trans xClass⟩
  have stable {x y : M.AtomIn (C.refinement.atomsAtThin C.zetaU)}
      (joined : M.SameBondComponentWithin (C.refinement.atomsAtThin C.zetaU) x y) :
      x.val ∈ M.componentOfClass (C.upSet S) c ↔ y.val ∈ M.componentOfClass (C.upSet S) c := by
    induction joined with
    | rel x y edge => exact ⟨adjacent edge, adjacent (M.bondAdjacent_symm edge)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (stable connected).mp member

/-- Full upper components are bounded by the original thin-U component
count; fullness derives the required path preservation for each component. -/
theorem q1215_option1_full_upper_component_count_le
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup) (S : Finset M.Atom) (attached : M.tb15YAttachment C S)
    (U : M.proposition1217UD) (state : U.state = S) (upper : U.upper = C.upSet S) :
    M.proposition1217FullComponentNumber U ≤ M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) := by
  let F := {c : M.BondComponent (C.upSet S) // ∀ a ∈ M.componentOfClass (C.upSet S) c, M.degreeIn S a = 4}
  have anchors (c : F) : ∃ a ∈ C.refinement.atomsAtThin C.zetaU,
      a ∈ M.componentOfClass (C.upSet S) c.val := M.tb15Option1MeetsBase attached c.val
  let anchor (c : F) := (anchors c).choose
  have inBase (c : F) : anchor c ∈ C.refinement.atomsAtThin C.zetaU := (anchors c).choose_spec.1
  have inComponent (c : F) : anchor c ∈ M.componentOfClass (C.upSet S) c.val := (anchors c).choose_spec.2
  let f : F → M.BondComponent (C.refinement.atomsAtThin C.zetaU) := fun c =>
    M.atomBondComponent (C.refinement.atomsAtThin C.zetaU) ⟨anchor c, inBase c⟩
  have injective : Function.Injective f := by
    intro c₁ c₂ equal
    have connected := (M.bondComponentMk_eq_iff (C.refinement.atomsAtThin C.zetaU)
      ⟨anchor c₁, inBase c₁⟩ ⟨anchor c₂, inBase c₂⟩).mp equal
    have shared := full_component_captures_base_path path top bottom C S c₁.val c₁.property connected (inComponent c₁)
    obtain ⟨_, class₁⟩ := (M.mem_componentOfClass (C.upSet S) c₁.val (anchor c₂)).mp shared
    obtain ⟨_, class₂⟩ := (M.mem_componentOfClass (C.upSet S) c₂.val (anchor c₂)).mp (inComponent c₂)
    exact Subtype.ext (class₁.symm.trans class₂)
  have count := Fintype.card_le_of_injective f injective
  unfold proposition1217FullComponentNumber
  rw [state, upper]
  simpa only [bondComponentNumber, Nat.card_eq_fintype_card] using count

/-- The actual inner traces derive their full-upper-component bound from
original Y component attachments, without terminal anchoring assumptions. -/
theorem q1215_inner_traces_full_upper_component_count_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) {C : M.Opt1Setup} (geometry : M.Opt1Geometry C)
    (attached : ∀ y (hy : y ∈ C.Ycomp),
      (M.udBondsBetween C.hbond (M.componentOfAtomIn C.Ycomp ⟨y, hy⟩)
        (C.refinement.atomsAtThin C.zetaU)).Nonempty)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (U : M.proposition1217UD) (state : U.state = T) (upper : U.upper = C.upSet T) :
    M.proposition1217FullComponentNumber U ≤ M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) :=
  q1215_option1_full_upper_component_count_le path top bottom C T
    (q1215_inner_traces_Y_attachment path acyclic regular top bottom full geometry attached first last)
    U state upper

end Boltzmann.Molecule.RawIncidence
