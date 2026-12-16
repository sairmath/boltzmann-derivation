module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourNativeLayerComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedIteration

/-!
# Upper-component budget for actual UD-boundary operations

Every native upper component keeps a distinct original upper-component
identity. If the unique boundary is a UD connection, no bond inside the
upper layer crosses the removed subset, so at least one whole upper
component disappears. This strict potential telescopes on the already
constructed actual trace and bounds its UD-boundary counter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- A unique UD boundary removes a whole original upper component. -/
theorem p1218_stageFour_ud_boundary_removes_upper_component
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (U : M.proposition1217UD) (A : Finset M.Atom) (inside : A ⊆ U.upper) {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (connection : M.proposition1217IsUDConnection U e.val) :
    ∃ c : M.BondComponent U.upper, M.toyBondComponentAtoms U.upper c ⊆ A := by
  classical
  have boundaryMember : e ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
    rw [boundary]
    exact Finset.mem_singleton_self _
  have lowerEnd : hbond.parentAtom e ∈ U.lower ∨ hbond.childAtom e ∈ U.lower := by
    obtain ⟨_, p, _, q, lower, via | via⟩ := connection
    · exact Or.inr (hbond.eq_childAtom_of_parentVia via ▸ lower)
    · exact Or.inl (hbond.eq_parentAtom_of_parentVia via ▸ lower)
  have stableParent (x y : M.AtomIn U.upper) (parent : M.Parent x.val y.val) :
      x.val ∈ A ↔ y.val ∈ A := by
    obtain ⟨c, parentEq, childEq⟩ := (hbond.parent_iff_exists_bondEdge x.val y.val).mp parent
    have absent : c ∉ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      intro member
      have equal : c = e := Finset.mem_singleton.mp (boundary ▸ member)
      rcases lowerEnd with lower | lower
      · exact Finset.disjoint_left.mp U.disjoint_parts (equal ▸ parentEq ▸ x.property) lower
      · exact Finset.disjoint_left.mp U.disjoint_parts (equal ▸ childEq ▸ y.property) lower
    constructor
    · intro first
      by_contra last
      apply absent
      apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) c).mpr
      refine ⟨Or.inl ⟨parentEq ▸ first, ?_⟩, fun _ _ => Finset.mem_univ _⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, childEq ▸ last⟩
    · intro last
      by_contra first
      apply absent
      apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) c).mpr
      refine ⟨Or.inr ⟨?_, childEq ▸ last⟩, fun _ _ => Finset.mem_univ _⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, parentEq ▸ first⟩
  have stable : ∀ x y : M.AtomIn U.upper, M.SameBondComponentWithin U.upper x y →
      (x.val ∈ A ↔ y.val ∈ A) := by
    intro x y path
    induction path with
    | rel x y edge => exact edge.elim (stableParent x y) (fun backward => (stableParent y x backward).symm)
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ first last => exact first.trans last
  obtain ⟨cross, _⟩ := (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) e).mp boundaryMember
  have nonempty : A.Nonempty := cross.elim (fun forward => ⟨_, forward.1⟩) (fun backward => ⟨_, backward.2⟩)
  obtain ⟨a, member⟩ := nonempty
  let root : M.AtomIn U.upper := ⟨a, inside member⟩
  refine ⟨M.atomBondComponent U.upper root, ?_⟩
  intro b hb
  have bUpper := M.toyBondComponentAtoms_subset U.upper (M.atomBondComponent U.upper root) hb
  have equal := (M.toy_mem_bondComponentAtoms U.upper (M.atomBondComponent U.upper root) ⟨b, bUpper⟩).mp hb
  have path := (M.bondComponentMk_eq_iff U.upper ⟨b, bUpper⟩ root).mp equal
  exact (stable _ _ path).mpr member

/-- Actual upper-component count never increases, and every UD-boundary
operation consumes at least one original upper-component identity. -/
theorem p1218_stageFour_free_upper_component_potential
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    Fintype.card (free.incidence.BondComponent W.upper) +
      (if data.incidence.proposition1217IsUDConnection U e.val then 1 else 0) ≤
    Fintype.card (data.incidence.BondComponent U.upper) := by
  classical
  intro free W
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  let components : free.incidence.BondComponent W.upper ↪ data.incidence.BondComponent U.upper :=
    p1218_stageFour_free_layer_component_original data wf hbond U.upper A boundary
  by_cases connection : data.incidence.proposition1217IsUDConnection U e.val
  · rw [ite_eq_left connection]
    obtain ⟨removed, contained⟩ := p1218_stageFour_ud_boundary_removes_upper_component data.incidence hbond U A inside boundary connection
    have absent : removed ∉ Set.range components := by
      rintro ⟨c, equal⟩
      let representative : free.incidence.AtomIn W.upper := Quotient.out c
      have representativeEq : free.incidence.atomBondComponent W.upper representative = c := Quotient.out_eq c
      have originalEq : data.incidence.atomBondComponent U.upper
          ⟨(atoms representative.val).val, (Finset.mem_filter.mp representative.property).2⟩ = removed :=
        (congrArg components representativeEq).trans equal
      have originalMember := (data.incidence.toy_mem_bondComponentAtoms U.upper removed
        ⟨(atoms representative.val).val, (Finset.mem_filter.mp representative.property).2⟩).mpr originalEq
      exact (Finset.mem_compl.mp (of_decide_eq_true (atoms representative.val).property)) (contained originalMember)
    exact Fintype.card_lt_of_injective_of_notMem components components.injective absent
  · rw [ite_eq_right connection, Nat.add_zero]
    exact Fintype.card_le_of_embedding components

/-- The UD-boundary count of any recorded actual fixed execution and its
remaining upper-component count share one initial upper-component budget. -/
theorem p1218_stageFour_actual_fixed_trace_upper_budget
    {data last : MoleculeData} {U : data.incidence.proposition1217UD}
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualFixedTrace data U tallies last V n) :
    n + Fintype.card (last.incidence.BondComponent V.upper) ≤
      Fintype.card (data.incidence.BondComponent U.upper) := by
  classical
  induction trace with
  | nil data U => simp only [Nat.zero_add, le_refl]
  | cons data wf hbond U whole A inside full e boundary tally start rest ih =>
      have potential := p1218_stageFour_free_upper_component_potential data wf hbond U whole A inside boundary
      omega

end Boltzmann.Molecule.RawIncidence
