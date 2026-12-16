module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.ActualRefiningPrefixCount
public import Boltzmann.Molecule.ODeletionSelectedComponentCarriers
public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.Cutting.Prop123Components
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Original complete-component and EMPTY budget for an actual deletion prefix

The complete edge-component carrier is the disjoint sum of whole atom-bond
components and literal EMPTY edges. One actual O surgery can split only the
component containing its two replacement edges, and adds at most one complete
component. The same prefix therefore costs at most its actual number of
surgeries. The final source bound reads Clause B and lifespan from either
original qualified family, never from the current target.

This is the original-root predecessor for the UP Four/EMPTY ledger. It does
not bound fragments of an arbitrary later free cut or complete Proposition 9.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem atom_owner_parent (data : MoleculeData) (wf : data.WellFormed)
    {a b : data.incidence.Atom} (parent : data.incidence.Parent a b) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts b := by
  obtain ⟨edge, _, first, second⟩ := parent
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts a .bottom edge first).symm.trans
      (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        wf.atomsHaveTwoBottomPorts b .top edge second)

private theorem atom_owner_same (data : MoleculeData) (wf : data.WellFormed)
    {a b : data.incidence.AtomIn Finset.univ}
    (same : data.incidence.SameBondComponentWithin Finset.univ a b) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a.1 =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts b.1 := by
  induction same with
  | rel a b adjacent =>
      rcases adjacent with parent | parent
      · exact atom_owner_parent data wf parent
      · exact (atom_owner_parent data wf parent).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

private def atomOwner (data : MoleculeData) (wf : data.WellFormed) :
    data.incidence.BondComponent Finset.univ → data.incidence.MoleculeComponent :=
  Quotient.lift
    (fun atom => data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom.1)
    (fun _ _ same => atom_owner_same data wf same)

private theorem incident_atoms_same (data : MoleculeData) (wf : data.WellFormed)
    {edge : data.incidence.Edge} {a b : data.incidence.Atom} {sa sb : Side}
    (first : data.incidence.EdgeAtAtomOnSide a sa edge)
    (second : data.incidence.EdgeAtAtomOnSide b sb edge) :
    data.incidence.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩ =
      data.incidence.atomBondComponent Finset.univ ⟨b, Finset.mem_univ b⟩ := by
  apply Quotient.sound
  cases sa <;> cases sb
  · have equal := wf.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide first second
    subst b
    exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (Or.inl
      ⟨edge, data.incidence.parentVia_of_edgeAtAtomOnSide wf.linePathWellFormed first second⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inr
      ⟨edge, data.incidence.parentVia_of_edgeAtAtomOnSide wf.linePathWellFormed second first⟩)
  · have equal := wf.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide first second
    subst b
    exact Relation.EqvGen.refl _

private def edgePort (data : MoleculeData) (wf : data.WellFormed)
    (edge : data.incidence.Edge) (nonempty : data.incidence.edgeForm edge ≠ .emptyEnd) :
    data.incidence.Port :=
  Classical.choose ((data.incidence.edge_ne_emptyEnd_iff_exists_port
    wf.linePathWellFormed edge).mp nonempty)

private theorem edgePort_incidence (data : MoleculeData) (wf : data.WellFormed)
    (edge : data.incidence.Edge) (nonempty : data.incidence.edgeForm edge ≠ .emptyEnd) :
    data.incidence.EdgeAtAtomOnSide (data.incidence.portAtom (edgePort data wf edge nonempty))
      (data.incidence.portSide (edgePort data wf edge nonempty)) edge :=
  (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨edgePort data wf edge nonempty, rfl, rfl,
      Classical.choose_spec ((data.incidence.edge_ne_emptyEnd_iff_exists_port
        wf.linePathWellFormed edge).mp nonempty)⟩

private def edgeTag (data : MoleculeData) (wf : data.WellFormed)
    (edge : data.incidence.Edge) :
    data.incidence.BondComponent Finset.univ ⊕ ↥data.incidence.emptyEndEdges :=
  if empty : data.incidence.edgeForm edge = .emptyEnd then
    Sum.inr ⟨edge, (data.incidence.mem_emptyEndEdges edge).mpr empty⟩
  else Sum.inl (data.incidence.atomBondComponent Finset.univ
    ⟨data.incidence.portAtom (edgePort data wf edge empty), Finset.mem_univ _⟩)

private theorem edgeTag_incidence (data : MoleculeData) (wf : data.WellFormed)
    {edge : data.incidence.Edge} {atom : data.incidence.Atom} {side : Side}
    (incidence : data.incidence.EdgeAtAtomOnSide atom side edge) :
    edgeTag data wf edge = Sum.inl
      (data.incidence.atomBondComponent Finset.univ ⟨atom, Finset.mem_univ atom⟩) := by
  obtain ⟨port, _, _, attached⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incidence
  have nonempty := (data.incidence.edge_ne_emptyEnd_iff_exists_port
    wf.linePathWellFormed edge).mpr ⟨port, attached⟩
  simp only [edgeTag, dite_eq_right nonempty]
  exact congrArg Sum.inl
    (incident_atoms_same data wf (edgePort_incidence data wf edge nonempty) incidence)

private theorem edgeTag_same (data : MoleculeData) (wf : data.WellFormed)
    {first second : data.incidence.Edge}
    (same : data.incidence.SameMoleculeComponent first second) :
    edgeTag data wf first = edgeTag data wf second := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨atom, firstSide, secondSide, firstIncidence, secondIncidence⟩ := adjacent
      exact (edgeTag_incidence data wf firstIncidence).trans
        (edgeTag_incidence data wf secondIncidence).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

private def componentTag (data : MoleculeData) (wf : data.WellFormed) :
    data.incidence.MoleculeComponent →
      data.incidence.BondComponent Finset.univ ⊕ ↥data.incidence.emptyEndEdges :=
  Quotient.lift (edgeTag data wf) (fun _ _ same => edgeTag_same data wf same)

private def completeComponentEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (data.incidence.BondComponent Finset.univ ⊕ ↥data.incidence.emptyEndEdges) ≃
      data.incidence.MoleculeComponent where
  toFun
    | Sum.inl component => atomOwner data wf component
    | Sum.inr edge => data.incidence.moleculeComponentOfEdge edge.1
  invFun := componentTag data wf
  left_inv item := by
    cases item with
    | inl component =>
        refine Quotient.inductionOn component ?_
        intro atom
        exact edgeTag_incidence data wf (RawIncidence.edgeAtAtomOnBottom_portEdge
          (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom.1).first_mem)
    | inr edge =>
        change edgeTag data wf edge.1 = Sum.inr edge
        simp only [edgeTag, dite_eq_left ((data.incidence.mem_emptyEndEdges edge.1).mp edge.2)]
  right_inv component := by
    refine Quotient.inductionOn component ?_
    intro edge
    change (match edgeTag data wf edge with
      | Sum.inl component => atomOwner data wf component
      | Sum.inr empty => data.incidence.moleculeComponentOfEdge empty.1) =
        data.incidence.moleculeComponentOfEdge edge
    by_cases empty : data.incidence.edgeForm edge = .emptyEnd
    · simp only [edgeTag, dite_eq_left empty]
    · simp only [edgeTag, dite_eq_right empty]
      exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        wf.atomsHaveTwoBottomPorts _ _ edge (edgePort_incidence data wf edge empty)).symm

private theorem complete_count (data : MoleculeData) (wf : data.WellFormed) :
    data.incidence.bondComponentNumber Finset.univ +
      GoodnessContext.emptyEndCount data.incidence = Nat.card data.incidence.MoleculeComponent := by
  have count := Nat.card_congr (completeComponentEquiv data wf)
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, data.incidence.def128_card_bondComponent] at count
  exact count

private def replacementRelation {source target : MoleculeData}
    (deletion : ODeletion source target)
    (first second : target.incidence.MoleculeComponent) : Prop :=
  first = second ∨
    ((first = target.incidence.moleculeComponentOfEdge deletion.firstReplacement ∨
      first = target.incidence.moleculeComponentOfEdge deletion.secondReplacement) ∧
     (second = target.incidence.moleculeComponentOfEdge deletion.firstReplacement ∨
      second = target.incidence.moleculeComponentOfEdge deletion.secondReplacement))

private theorem replacementRelation_symm {source target : MoleculeData}
    (deletion : ODeletion source target) {first second : target.incidence.MoleculeComponent}
    (related : replacementRelation deletion first second) :
    replacementRelation deletion second first := by
  rcases related with equal | ⟨firstPinned, secondPinned⟩
  · exact Or.inl equal.symm
  · exact Or.inr ⟨secondPinned, firstPinned⟩

private theorem replacementRelation_trans {source target : MoleculeData}
    (deletion : ODeletion source target) {first second third : target.incidence.MoleculeComponent}
    (firstRelated : replacementRelation deletion first second)
    (secondRelated : replacementRelation deletion second third) :
    replacementRelation deletion first third := by
  rcases firstRelated with rfl | ⟨firstPinned, secondPinned⟩
  · exact secondRelated
  rcases secondRelated with rfl | ⟨_, thirdPinned⟩
  · exact Or.inr ⟨firstPinned, secondPinned⟩
  · exact Or.inr ⟨firstPinned, thirdPinned⟩

private theorem site_edge_pinned {source target : MoleculeData}
    (deletion : ODeletion source target) {edge : source.incidence.Edge} {side : Side}
    (incidence : source.incidence.EdgeAtAtomOnSide deletion.site.atom side edge) :
    target.incidence.moleculeComponentOfEdge (deletion.edgeMap edge) =
        target.incidence.moleculeComponentOfEdge deletion.firstReplacement ∨
      target.incidence.moleculeComponentOfEdge (deletion.edgeMap edge) =
        target.incidence.moleculeComponentOfEdge deletion.secondReplacement := by
  cases side with
  | bottom =>
      rcases (deletion.site.bottom_edges edge).mp incidence with rfl | rfl
      · exact Or.inl (congrArg target.incidence.moleculeComponentOfEdge deletion.edgeMap_first_lower)
      · exact Or.inr (congrArg target.incidence.moleculeComponentOfEdge deletion.edgeMap_second_lower)
  | top =>
      rcases (deletion.site.top_edges edge).mp incidence with rfl | rfl
      · exact Or.inl (congrArg target.incidence.moleculeComponentOfEdge deletion.edgeMap_first_upper)
      · exact Or.inr (congrArg target.incidence.moleculeComponentOfEdge deletion.edgeMap_second_upper)

private theorem mapped_source_same {source target : MoleculeData}
    (deletion : ODeletion source target) {first second : source.incidence.Edge}
    (same : source.incidence.SameMoleculeComponent first second) :
    replacementRelation deletion
      (target.incidence.moleculeComponentOfEdge (deletion.edgeMap first))
      (target.incidence.moleculeComponentOfEdge (deletion.edgeMap second)) := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨atom, firstSide, secondSide, firstIncidence, secondIncidence⟩ := adjacent
      by_cases atSite : atom = deletion.site.atom
      · subst atom
        exact Or.inr ⟨site_edge_pinned deletion firstIncidence,
          site_edge_pinned deletion secondIncidence⟩
      · apply Or.inl
        apply Quotient.sound
        exact Relation.EqvGen.rel _ _ ⟨deletion.atomEquiv ⟨atom, atSite⟩,
          firstSide, secondSide,
          deletion.edgeAtAtomOnSide_map atom atSite firstIncidence,
          deletion.edgeAtAtomOnSide_map atom atSite secondIncidence⟩
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => exact replacementRelation_symm deletion ih
  | trans _ _ _ _ _ firstIH secondIH =>
      exact replacementRelation_trans deletion firstIH secondIH

private def sourceEdge {source target : MoleculeData}
    (deletion : ODeletion source target) (edge : target.incidence.Edge) : source.incidence.Edge :=
  Classical.choose (deletion.edgeMap_surjective edge)

private theorem sourceEdge_map {source target : MoleculeData}
    (deletion : ODeletion source target) (edge : target.incidence.Edge) :
    deletion.edgeMap (sourceEdge deletion edge) = edge :=
  Classical.choose_spec (deletion.edgeMap_surjective edge)

private def componentCollapse {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.MoleculeComponent → source.incidence.MoleculeComponent :=
  Quotient.lift
    (fun edge => source.incidence.moleculeComponentOfEdge (sourceEdge deletion edge))
    (fun first second same => (source.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr
      (deletion.sameMoleculeComponent_of_target same
        (sourceEdge deletion first) (sourceEdge deletion second)
        (sourceEdge_map deletion first) (sourceEdge_map deletion second)))

private theorem collapse_fiber {source target : MoleculeData}
    (deletion : ODeletion source target) {first second : target.incidence.MoleculeComponent}
    (equal : componentCollapse deletion first = componentCollapse deletion second) :
    replacementRelation deletion first second := by
  revert equal
  refine Quotient.inductionOn₂ first second ?_
  intro first second equal
  change replacementRelation deletion (target.incidence.moleculeComponentOfEdge first)
    (target.incidence.moleculeComponentOfEdge second)
  have same := (source.incidence.moleculeComponentOfEdge_eq_iff _ _).mp equal
  have related := mapped_source_same deletion same
  simpa only [sourceEdge_map] using related

private theorem complete_step_growth {source target : MoleculeData}
    (deletion : ODeletion source target) :
    Nat.card target.incidence.MoleculeComponent ≤ Nat.card source.incidence.MoleculeComponent + 1 := by
  letI : Fintype target.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype source.incidence.MoleculeComponent := Fintype.ofFinite _
  let second := target.incidence.moleculeComponentOfEdge deletion.secondReplacement
  have injective : (↑((Finset.univ : Finset target.incidence.MoleculeComponent).erase second) :
      Set target.incidence.MoleculeComponent).InjOn (componentCollapse deletion) := by
    intro first firstMember other otherMember equal
    have firstNot := (Finset.mem_erase.mp firstMember).1
    have otherNot := (Finset.mem_erase.mp otherMember).1
    rcases collapse_fiber deletion equal with equal | ⟨firstPinned, otherPinned⟩
    · exact equal
    · rcases firstPinned with firstEq | firstEq
      · rcases otherPinned with otherEq | otherEq
        · exact firstEq.trans otherEq.symm
        · exact (otherNot otherEq).elim
      · exact (firstNot firstEq).elim
  have card := Finset.card_le_card_of_injOn (componentCollapse deletion)
    (s := (Finset.univ : Finset target.incidence.MoleculeComponent).erase second)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) injective
  have erase := Finset.card_erase_add_one (Finset.mem_univ second)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [← Finset.card_univ, ← Finset.card_univ]
  omega

/-- One literal O deletion adds at most one complete component, including
both existing and newly created EMPTY edges. -/
theorem q97_actual_oDeletion_component_empty_growth {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.bondComponentNumber Finset.univ + GoodnessContext.emptyEndCount target.incidence ≤
      source.incidence.bondComponentNumber Finset.univ + GoodnessContext.emptyEndCount source.incidence + 1 := by
  rw [complete_count target deletion.targetWellFormed,
    complete_count source deletion.sourceWellFormed]
  exact complete_step_growth deletion

/-- The same partial prefix pays one component/EMPTY growth per actual
surgery. The identity prefix and zero-atom targets are included. -/
theorem q97_actual_prefix_component_empty_growth {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    target.incidence.bondComponentNumber Finset.univ + GoodnessContext.emptyEndCount target.incidence ≤
      source.incidence.bondComponentNumber Finset.univ + GoodnessContext.emptyEndCount source.incidence +
        trace.stepCount := by
  induction trace with
  | done data wf => exact le_rfl
  | step first rest ih =>
      have step := q97_actual_oDeletion_component_empty_growth first
      change _ ≤ _ + (rest.stepCount + 1)
      omega

/-- The original two-family Clause B and lifespan pay the complete current
components and EMPTY ends by original H plus the actual deletion count. -/
theorem q97_qualified_prefix_component_empty_budget
    (p : MoleculeData.Definition320Parameters) (family : Family)
    (source : InitialGainMolecule) (member : QualifiedMember p family source)
    {target : MoleculeData} (trace : ODeletionPrefix source.molecule.data target) :
    target.incidence.bondComponentNumber Finset.univ + GoodnessContext.emptyEndCount target.incidence ≤
      source.molecule.data.layers.rootLineNumber + trace.stepCount := by
  have original : source.molecule.data.incidence.bondComponentNumber Finset.univ +
      GoodnessContext.emptyEndCount source.molecule.data.incidence ≤
        source.molecule.data.layers.rootLineNumber := by
    have bounded := member.1
    cases family with
    | regular =>
        exact source.molecule.data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber
          source.molecule.wellFormed bounded.2.2.2.2.1 bounded.2.2.1
    | error =>
        exact source.molecule.data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber
          source.molecule.wellFormed bounded.1.2.2.2.2.2.1 bounded.1.2.2.1
  exact (q97_actual_prefix_component_empty_growth trace).trans
    (Nat.add_le_add_right original trace.stepCount)

end
end Boltzmann.HardSphere.Proposition97Qualified
