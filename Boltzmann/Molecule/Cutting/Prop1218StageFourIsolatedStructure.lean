module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedOutputEdges
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeProper
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeComponents

/-!
# Structural invariants on the actual isolated free remainder

The literal original-edge injection supplies the native bond injection and
its oriented endpoints. Source forests restrict along these exact maps.
Together with unchanged visibility and degrees this preserves the full UD
partition, no-top condition and lower ov-properness on the actual output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics MoleculeData.GeneralCutComponents

/-- The native bonds of the actual isolated free output inject into the
literal original bonds with the same two oriented endpoint atoms. -/
theorem p1218_stageFour_isolated_bond_embedding
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let ports := generalCutOutputPortEquiv data wf Aᶜ true
    ∃ bonds : free.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b)) ∧
      (∀ b, (atoms (native.childAtom b)).val = hbond.childAtom (bonds b)) ∧
      (∀ b, (bonds b).val =
        data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) := by
  classical
  intro free native atoms ports
  let M := data.incidence
  let edges := p1218_stageFour_isolated_output_edges data wf hbond A boundary true
  let original : free.incidence.BondEdge → M.BondEdge := fun b =>
    ⟨edges b.val, (p1218_stageFour_isolated_output_edges_form data wf hbond A boundary true b.val).symm.trans b.property⟩
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Aᶜ true
  have incident (b : free.incidence.BondEdge) (side : Side) :
      M.portEdge (ports (native.portOnSide b side)).val = (original b).val := by
    rw [← p1218_stageFour_isolated_output_edges_port data wf hbond A boundary true,
      native.portEdge_portOnSide]
  have via (b : free.incidence.BondEdge) : M.ParentVia (original b).val
      (atoms (native.parentAtom b)).val (atoms (native.childAtom b)).val := by
    refine ⟨(original b).property, ?_, ?_⟩
    · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨(ports (native.portOnSide b .bottom)).val, owner _,
        (sides _).symm.trans (native.portSide_portOnSide b .bottom), incident b .bottom⟩
    · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨(ports (native.portOnSide b .top)).val, owner _,
        (sides _).symm.trans (native.portSide_portOnSide b .top), incident b .top⟩
  have injective : Function.Injective original := by
    intro b c equal
    exact Subtype.ext (edges.injective (congrArg Subtype.val equal))
  exact ⟨⟨original, injective⟩, fun b => hbond.eq_parentAtom_of_parentVia (via b),
    fun b => hbond.eq_childAtom_of_parentVia (via b), fun b => (incident b .bottom).symm⟩

/-- The actual isolated free remainder has precisely the original parent
relations between its literal retained atoms. -/
theorem p1218_stageFour_isolated_parent_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    ∀ a b : free.incidence.Atom,
      free.incidence.Parent a b ↔ data.incidence.Parent (atoms a).val (atoms b).val := by
  classical
  intro free atoms a b
  let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
  obtain ⟨bonds, parents, children, _⟩ := p1218_stageFour_isolated_bond_embedding data wf hbond A boundary
  constructor
  · rintro ⟨edge, via⟩
    let bond : free.incidence.BondEdge := ⟨edge, via.1⟩
    have parent : a = native.parentAtom bond := native.eq_parentAtom_of_parentVia via
    have child : b = native.childAtom bond := native.eq_childAtom_of_parentVia via
    rw [parent, child, parents, children]
    exact ⟨(bonds bond).val, hbond.parentVia_endpoints (bonds bond)⟩
  · rintro ⟨edge, via⟩
    let original : data.incidence.BondEdge := ⟨edge, via.1⟩
    have parent : (atoms a).val = hbond.parentAtom original := hbond.eq_parentAtom_of_parentVia via
    have child : (atoms b).val = hbond.childAtom original := hbond.eq_childAtom_of_parentVia via
    obtain ⟨bond, _, _, p, q⟩ := p1218_actual_free_selected_bond data wf hbond Aᶜ original
      (parent ▸ of_decide_eq_true (atoms a).property) (child ▸ of_decide_eq_true (atoms b).property)
    have first : a = native.parentAtom bond := atoms.injective (Subtype.ext (parent.trans p.symm))
    have last : b = native.childAtom bond := atoms.injective (Subtype.ext (child.trans q.symm))
    rw [first, last]
    exact ⟨bond.val, native.parentVia_endpoints bond⟩

private theorem isolated_free_forest
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (S : Finset data.incidence.Atom) (forest : data.incidence.IsForestIn hbond S) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    free.incidence.IsForestIn native (Finset.univ.filter (fun a => (atoms a).val ∈ S)) := by
  classical
  intro free native atoms
  let M := data.incidence
  let B : Finset free.incidence.Atom := Finset.univ.filter (fun a => (atoms a).val ∈ S)
  obtain ⟨bonds, parents, children, _⟩ := p1218_stageFour_isolated_bond_embedding data wf hbond A boundary
  let vertices : free.incidence.AtomIn B ↪ M.AtomIn S := {
    toFun := fun a => ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩
    inj' := by
      intro a b equal
      apply Subtype.ext
      apply atoms.injective
      apply Subtype.ext
      exact congrArg (fun c : M.AtomIn S => c.val) equal }
  have retained (b : free.incidence.BondIn native B) : bonds b.val ∈ M.bondsWithin hbond S := by
    obtain ⟨parent, child⟩ := (free.incidence.mem_bondsWithin native B b.val).mp b.property
    apply (M.mem_bondsWithin hbond S (bonds b.val)).mpr
    constructor
    · rw [← parents]
      exact (Finset.mem_filter.mp parent).2
    · rw [← children]
      exact (Finset.mem_filter.mp child).2
  let edges : free.incidence.BondIn native B ↪ M.BondIn hbond S := {
    toFun := fun b => ⟨bonds b.val, retained b⟩
    inj' := by
      intro a b equal
      apply Subtype.ext
      apply bonds.injective
      exact congrArg Subtype.val equal }
  have endpoints (b : free.incidence.BondIn native B) :
      (M.inducedBondMultigraph hbond S).endpoints (edges b) =
        Sym2.map vertices ((free.incidence.inducedBondMultigraph native B).endpoints b) := by
    change Sym2.mk ⟨hbond.parentAtom (bonds b.val), _⟩ ⟨hbond.childAtom (bonds b.val), _⟩ =
      Sym2.map vertices (Sym2.mk ⟨native.parentAtom b.val, _⟩ ⟨native.childAtom b.val, _⟩)
    rw [Sym2.map_mk]
    apply congrArg₂ Sym2.mk
    · exact Subtype.ext (parents b.val).symm
    · exact Subtype.ext (children b.val).symm
  have sourceForest : (M.inducedBondMultigraph hbond S).IsForest := by
    apply (M.inducedBondMultigraph hbond S).circuitRank_eq_zero_iff_isForest.mp
    exact (M.inducedBondMultigraph_circuitRank_eq_recollisionNumber hbond S).trans forest
  have nativeForest := p1218_forest_of_embeddings
    (free.incidence.inducedBondMultigraph native B) (M.inducedBondMultigraph hbond S)
    vertices edges endpoints sourceForest
  exact (free.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber native B).symm.trans
    ((free.incidence.inducedBondMultigraph native B).circuitRank_eq_zero_iff_isForest.mpr nativeForest)

private theorem isolated_free_lower_proper
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.proposition1218StageThreeOvProper native W.state W.lower := by
  classical
  intro free native W
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  have lower {a : free.incidence.Atom} (member : a ∈ W.lower) : (atoms a).val ∈ U.lower :=
    (Finset.mem_filter.mp member).2
  have degree (a : free.incidence.Atom) :
      free.incidence.degreeIn W.state a = data.incidence.degreeIn U.state (atoms a).val := by
    have same := p1218_actual_free_output_degree_sdiff data wf Aᶜ ∅ (Finset.empty_subset _) a
    rw [whole]
    change free.incidence.degreeIn Finset.univ a = data.incidence.degreeIn Finset.univ (atoms a).val
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using same
  have adjacent (a b : free.incidence.Atom)
      (near : free.incidence.proposition1218OvAdjacentIn W.state a b) :
      data.incidence.proposition1218OvAdjacentIn U.state (atoms a).val (atoms b).val := by
    rw [whole]
    rcases near with forward | backward
    · exact Or.inl ((p1218_actual_free_ovParent_iff data wf Aᶜ a b).mp forward)
    · exact Or.inr ((p1218_actual_free_ovParent_iff data wf Aᶜ b a).mp backward)
  refine ⟨isolated_free_forest data wf hbond A boundary U.lower proper.1, ?_, ?_⟩
  · intro a member
    rw [degree]
    exact proper.2.1 _ (lower member)
  · intro a ha b hb aThree bThree near
    have originalNear : data.incidence.proposition1218StageThreeSelectNear U.state U.lower
        (atoms a).val (atoms b).val := by
      rcases near with same | edge | ⟨middle, member, first, last⟩
      · exact Or.inl (congrArg (fun a => (atoms a).val) same)
      · exact Or.inr (Or.inl (adjacent a b edge))
      · exact Or.inr (Or.inr ⟨(atoms middle).val, lower member,
          adjacent a middle first, adjacent middle b last⟩)
    apply atoms.injective
    apply Subtype.ext
    exact proper.2.2 _ (lower ha) _ (lower hb)
      ((degree a).symm.trans aThree) ((degree b).symm.trans bThree) originalNear

/-- The actual isolated free remainder retains the full source structural
invariants for removal in either layer, with no native certificate input. -/
theorem p1218_isolated_free_structure
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.IsRegular ∧ free.incidence.NoTwoOvSegments ∧
      free.incidence.proposition1217IsUDMolecule native W ∧
      free.incidence.NoCTopFixedEndIn W.state W.upper ∧
      free.incidence.proposition1218StageThreeOvProper native W.state W.lower := by
  classical
  intro free native W
  obtain ⟨_, noReverse, nativeNoTop, upperDegrees, lowerDegrees⟩ :=
    p1218_actual_free_partition_local_invariants data wf U whole ud noTop A
  refine ⟨GeneralCutOutputRegular.generalCutOutputData_isRegular data wf Aᶜ regular true,
    p1218_actual_output_noTwoOvSegments data wf noTwo Aᶜ true,
    ⟨isolated_free_forest data wf hbond A boundary U.upper ud.1,
      isolated_free_forest data wf hbond A boundary U.lower ud.2.1,
      upperDegrees, lowerDegrees, noReverse⟩, nativeNoTop,
    isolated_free_lower_proper data wf hbond U whole proper A boundary⟩

/-- The actual isolated free remainder retains the full source structural
invariants needed by the next Stage 4 step, with no native certificate input. -/
theorem p1218_stageFour_isolated_free_structure
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.IsRegular ∧ free.incidence.NoTwoOvSegments ∧
      free.incidence.proposition1217IsUDMolecule native W ∧
      free.incidence.NoCTopFixedEndIn W.state W.upper ∧
      free.incidence.proposition1218StageThreeOvProper native W.state W.lower := by
  classical
  intro free native W
  obtain ⟨_, noReverse, nativeNoTop, upperDegrees, lowerDegrees, _⟩ :=
    p1218_stageFour_free_partition_direction_degrees data wf U whole ud noTop A inside
  refine ⟨GeneralCutOutputRegular.generalCutOutputData_isRegular data wf Aᶜ regular true,
    p1218_actual_output_noTwoOvSegments data wf noTwo Aᶜ true,
    ⟨isolated_free_forest data wf hbond A boundary U.upper ud.1,
      isolated_free_forest data wf hbond A boundary U.lower ud.2.1,
      upperDegrees, lowerDegrees, noReverse⟩, nativeNoTop,
    isolated_free_lower_proper data wf hbond U whole proper A boundary⟩

end Boltzmann.Molecule.RawIncidence
