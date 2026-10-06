module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourNoTwoConnections
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFullBudget

/-!
# Actual removal of all detached full lower components

The selected set is determined by the source whole components: take every
full component contained entirely in the lower layer. It has empty boundary.
Its actual complement has no such component, by the literal isolated
component injection. When nonempty, the selected set has an actual complete
native tally charged to the original full lower-component number.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The union of source full whole components wholly contained in a layer. -/
noncomputable def p1218_stageFour_detached_lower_carrier (M : RawIncidence)
    (L : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun a => ∃ c : M.BondComponent Finset.univ,
    a ∈ M.toyBondComponentAtoms Finset.univ c ∧
      (∀ b ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ b = 4) ∧
      M.toyBondComponentAtoms Finset.univ c ⊆ L

/-- The source-selected cleanup consists of full lower atoms and has no
bond to its complement. -/
theorem p1218_stageFour_detached_lower_carrier_properties
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed) (L : Finset M.Atom) :
    let A := p1218_stageFour_detached_lower_carrier M L
    A ⊆ L ∧ M.r106IsFullIn Finset.univ A ∧
      M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅ := by
  intro A
  have inside : A ⊆ L := by
    intro a member
    obtain ⟨c, contains, _, lower⟩ := (Finset.mem_filter.mp member).2
    exact lower contains
  have full : M.r106IsFullIn Finset.univ A := by
    intro a member
    obtain ⟨c, contains, full, _⟩ := (Finset.mem_filter.mp member).2
    exact full a contains
  have closed (a b : M.Atom) (member : a ∈ A) (adjacent : M.BondAdjacent a b) : b ∈ A := by
    obtain ⟨c, contains, full, lower⟩ := (Finset.mem_filter.mp member).2
    have first := (M.toy_mem_bondComponentAtoms Finset.univ c ⟨a, Finset.mem_univ _⟩).mp contains
    have same : M.atomBondComponent Finset.univ ⟨b, Finset.mem_univ _⟩ =
        M.atomBondComponent Finset.univ ⟨a, Finset.mem_univ _⟩ :=
      (M.bondComponentMk_eq_iff Finset.univ _ _).mpr (Relation.EqvGen.rel _ _ adjacent.symm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c,
      (M.toy_mem_bondComponentAtoms Finset.univ c ⟨b, Finset.mem_univ _⟩).mpr (same.trans first), full, lower⟩
  refine ⟨inside, full, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro e member
  have adjacent : M.BondAdjacent (hbond.parentAtom e) (hbond.childAtom e) :=
    Or.inl ⟨e.val, hbond.parentVia_endpoints e⟩
  obtain ⟨cross, _⟩ := (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) e).mp member
  rcases cross with forward | backward
  · exact (Finset.mem_sdiff.mp forward.2).2 (closed _ _ forward.1 adjacent)
  · exact (Finset.mem_sdiff.mp backward.1).2 (closed _ _ backward.2 adjacent.symm)

/-- The actual free output of the source-selected cleanup has no full whole
component lying entirely in its lower layer. This is a generated terminal
property, including when the cleanup set is empty. -/
theorem p1218_stageFour_detached_lower_actual_terminal
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ) :
    let A := p1218_stageFour_detached_lower_carrier data.incidence U.lower
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    ∀ c : free.incidence.BondComponent Finset.univ,
      (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c, free.incidence.degreeIn Finset.univ a = 4) →
      ¬ free.incidence.toyBondComponentAtoms Finset.univ c ⊆ W.lower := by
  intro A free W c full lower
  let M := data.incidence
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  have boundary := (p1218_stageFour_detached_lower_carrier_properties M hbond U.lower).2.2
  let components := p1218_stageFour_isolated_component_original data wf hbond A boundary
  have commutes (a : free.incidence.Atom) :
      components (free.incidence.atomBondComponent Finset.univ ⟨a, Finset.mem_univ _⟩) =
        M.atomBondComponent Finset.univ ⟨(atoms a).val, Finset.mem_univ _⟩ := rfl
  obtain ⟨originalFull, notRemoved⟩ :=
    p1218_stageFour_isolated_full_component_original data wf hbond A boundary c full
  have originalLower : M.toyBondComponentAtoms Finset.univ (components c) ⊆ U.lower := by
    intro a member
    have original := (M.toy_mem_bondComponentAtoms Finset.univ (components c) ⟨a, Finset.mem_univ _⟩).mp member
    let r : free.incidence.AtomIn Finset.univ := Quotient.out c
    have repEq : M.atomBondComponent Finset.univ ⟨(atoms r.val).val, Finset.mem_univ _⟩ = components c :=
      (commutes r.val).symm.trans (congrArg components (Quotient.out_eq c))
    have path := (M.bondComponentMk_eq_iff Finset.univ _ _).mp (original.trans repEq.symm)
    have same := p1218_stageFour_isolated_component_membership M hbond Finset.univ A boundary _ _ path
    have outside : a ∉ A := fun removed =>
      (Finset.mem_compl.mp (of_decide_eq_true (atoms r.val).property)) (same.mp removed)
    let b := atoms.symm ⟨a, decide_eq_true (Finset.mem_compl.mpr outside)⟩
    have decoded : (atoms b).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
    have nativeComp : free.incidence.atomBondComponent Finset.univ ⟨b, Finset.mem_univ _⟩ = c := by
      apply components.injective
      rw [commutes]
      simpa only [decoded] using original
    have nativeMember := (free.incidence.toy_mem_bondComponentAtoms Finset.univ c ⟨b, Finset.mem_univ _⟩).mpr nativeComp
    have inLower := (Finset.mem_filter.mp (lower nativeMember)).2
    exact decoded ▸ inLower
  apply notRemoved
  intro a member
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, components c, member, originalFull, originalLower⟩

private theorem lower_full_connected_of_no_whole_component
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (U : M.proposition1217UD) (whole : U.state = Finset.univ)
    (noWhole : ∀ c : M.BondComponent Finset.univ,
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) →
      ¬ M.toyBondComponentAtoms Finset.univ c ⊆ U.lower) :
    ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty := by
  intro c full
  by_contra absent
  have empty := Finset.not_nonempty_iff_eq_empty.mp absent
  let C := M.componentOfClass U.lower c
  have noCross (a b : M.Atom) (member : a ∈ C) (upper : b ∈ U.upper)
      (adjacent : M.BondAdjacent a b) : False := by
    rcases adjacent with ⟨edge, via⟩ | ⟨edge, via⟩
    · let e : M.BondEdge := ⟨edge, via.1⟩
      have present : e ∈ M.udIntactBondsBetween hbond U.state C U.upper := by
        apply (M.ud_mem_udIntactBondsBetween hbond U.state C U.upper e).mpr
        refine ⟨Or.inl ⟨hbond.eq_parentAtom_of_parentVia via ▸ member,
          hbond.eq_childAtom_of_parentVia via ▸ upper⟩, ?_⟩
        rw [whole]
        exact fun _ _ => Finset.mem_univ _
      exact Finset.notMem_empty e (empty ▸ present)
    · let e : M.BondEdge := ⟨edge, via.1⟩
      have present : e ∈ M.udIntactBondsBetween hbond U.state C U.upper := by
        apply (M.ud_mem_udIntactBondsBetween hbond U.state C U.upper e).mpr
        refine ⟨Or.inr ⟨hbond.eq_parentAtom_of_parentVia via ▸ upper,
          hbond.eq_childAtom_of_parentVia via ▸ member⟩, ?_⟩
        rw [whole]
        exact fun _ _ => Finset.mem_univ _
      exact Finset.notMem_empty e (empty ▸ present)
  have closed (a b : M.Atom) (member : a ∈ C) (adjacent : M.BondAdjacent a b) : b ∈ C := by
    have parts : b ∈ U.upper ∪ U.lower := by rw [U.union_eq, whole]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp parts with upper | lower
    · exact False.elim (noCross a b member upper adjacent)
    · obtain ⟨aLower, original⟩ := (M.mem_componentOfClass U.lower c a).mp member
      have same : M.atomBondComponent U.lower ⟨b, lower⟩ = M.atomBondComponent U.lower ⟨a, aLower⟩ :=
        (M.bondComponentMk_eq_iff U.lower _ _).mpr (Relation.EqvGen.rel _ _ adjacent.symm)
      exact (M.mem_componentOfClass U.lower c b).mpr ⟨lower, same.trans original⟩
  have stable : ∀ a b : M.AtomIn Finset.univ, M.SameBondComponentWithin Finset.univ a b →
      (a.val ∈ C ↔ b.val ∈ C) := by
    intro a b path
    induction path with
    | rel a b adjacent => exact ⟨fun member => closed _ _ member adjacent,
        fun member => closed _ _ member adjacent.symm⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ first last => exact first.trans last
  let r : M.AtomIn U.lower := Quotient.out c
  have root : r.val ∈ C := (M.mem_componentOfClass U.lower c r.val).mpr ⟨r.property, Quotient.out_eq c⟩
  let global := M.atomBondComponent Finset.univ ⟨r.val, Finset.mem_univ _⟩
  have contained : M.toyBondComponentAtoms Finset.univ global ⊆ C := by
    intro a member
    have same := (M.toy_mem_bondComponentAtoms Finset.univ global ⟨a, Finset.mem_univ _⟩).mp member
    exact (stable _ _ ((M.bondComponentMk_eq_iff Finset.univ _ _).mp same)).mpr root
  apply noWhole global
  · intro a member
    rw [← whole]
    exact full a (contained member)
  · exact contained.trans (M.componentOfClass_subset U.lower c)

/-- Every full lower component of the actual cleaned molecule has a bond
to its upper layer: the original connectivity clause of Definition 13.12(ii). -/
theorem p1218_stageFour_detached_lower_actual_connected
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ) :
    let A := p1218_stageFour_detached_lower_carrier data.incidence U.lower
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    ∀ c : free.incidence.BondComponent W.lower,
      (∀ a ∈ free.incidence.componentOfClass W.lower c, free.incidence.degreeIn W.state a = 4) →
      (free.incidence.udIntactBondsBetween native W.state (free.incidence.componentOfClass W.lower c) W.upper).Nonempty := by
  intro A free W native
  exact lower_full_connected_of_no_whole_component free.incidence native W rfl
    (p1218_stageFour_detached_lower_actual_terminal data wf hbond U whole)

/-- A nonempty source-selected detached cleanup produces a complete actual
native tally; its Four count is at most the original full lower-component
number and its actual complement satisfies the generated terminal property. -/
theorem p1218_stageFour_detached_lower_actual_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (nonempty : (p1218_stageFour_detached_lower_carrier data.incidence U.lower).Nonempty) :
    let A := p1218_stageFour_detached_lower_carrier data.incidence U.lower
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    ∃ tally : fixed.incidence.proposition1217Tally,
      tally.start = Finset.univ ∧ tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
        ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} ∧
      (∀ c : free.incidence.BondComponent W.lower,
        (∀ a ∈ free.incidence.componentOfClass W.lower c, free.incidence.degreeIn W.state a = 4) →
        (free.incidence.udIntactBondsBetween
          (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
          W.state (free.incidence.componentOfClass W.lower c) W.upper).Nonempty) := by
  intro A fixed free W
  let M := data.incidence
  obtain ⟨inside, full, boundary⟩ := p1218_stageFour_detached_lower_carrier_properties M hbond U.lower
  have noTop : M.NoCTopFixedEndIn A A := by
    intro p member _kind _side fixed
    have intact : M.SegmentIntact A (M.portEdge p) :=
      p1218_stageFour_isolated_segmentIntact wf.linePathWellFormed Finset.univ A
        (Finset.subset_univ _) (p1218_stageFour_empty_boundary_isolated M hbond A boundary)
        (fun _ _ => Finset.mem_univ _) member (M.portAtom_mem_segmentAtoms p)
    have oldFixed : M.portForm Finset.univ p = .nonemptyEnd .fixed :=
      (M.portForm_univ p).trans ((M.portForm_of_intact intact).symm.trans fixed)
    have empty : M.fixedPortsIn Finset.univ (M.portAtom p) = ∅ :=
      (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty wf.atomsHaveTwoTopPorts
        wf.atomsHaveTwoBottomPorts Finset.univ (M.portAtom p)).mp (full _ member)
    have present : p ∈ M.fixedPortsIn Finset.univ (M.portAtom p) :=
      (M.mem_fixedPortsIn Finset.univ _ p).mpr ⟨rfl, oldFixed⟩
    exact Finset.notMem_empty p (empty ▸ present)
  obtain ⟨_, _, steps, fin, tally, _trace, _terminal, start, _recorded, _four, noB, no44, budget, _good⟩ :=
    p1218_actual_fixed_up_tally_of_noTop data wf regular noTwo nonempty noTop
  have lowerBudget : tally.fourCount ≤ Nat.card {c : M.BondComponent U.lower //
      ∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4} := by
    apply budget.trans
    apply le_trans (Finset.card_le_card ?_)
      (p1218_global_full_components_in_layer_count_le wf.linePathWellFormed (proposition1217_lower_subset_state U))
    intro c member
    obtain ⟨_, fullC, contained⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fullC, contained.trans inside⟩
  exact ⟨tally, start, noB, no44, lowerBudget,
    p1218_stageFour_detached_lower_actual_connected data wf hbond U whole⟩

end Boltzmann.Molecule.RawIncidence
