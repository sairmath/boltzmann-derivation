module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPartition
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedBondEmbedding
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeForest
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectProper

/-!
# Native forests and lower properness on the actual retained output

Restrict original forests using the literal native bond embedding. With
exact current-state degrees and ov-parenthood this supplies native UD
structure and lower ov-properness for the actual Stage 3 remainder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical Boltzmann.Combinatorics MoleculeData.GeneralCutComponents

/-- A forest in any original atom subset stays a forest on its actual
retained fixed-output atoms at any current state. -/
theorem p1218_actual_fixed_forest
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S : Finset data.incidence.Atom)
    (L : Finset data.incidence.Atom) (forest : data.incidence.IsForestIn hbond L) :
    let free := generalCutOutputData data wf Sᶜ false
    let native := (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    free.incidence.IsForestIn native (Finset.univ.filter (fun a => (atoms a).val ∈ L)) := by
  classical
  intro free native atoms
  let M := data.incidence
  let B : Finset free.incidence.Atom := Finset.univ.filter (fun a => (atoms a).val ∈ L)
  obtain ⟨bonds, parents, children, _, _⟩ := p1218_actual_fixed_bond_embedding data wf regular hbond S
  let vertices : free.incidence.AtomIn B ↪ M.AtomIn L := {
    toFun := fun a => ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩
    inj' := by
      intro a b equal
      apply Subtype.ext
      apply atoms.injective
      apply Subtype.ext
      exact congrArg (fun c : M.AtomIn L => c.val) equal }
  have retained (b : free.incidence.BondIn native B) : bonds b.val ∈ M.bondsWithin hbond L := by
    obtain ⟨parent, child⟩ := (free.incidence.mem_bondsWithin native B b.val).mp b.property
    apply (M.mem_bondsWithin hbond L (bonds b.val)).mpr
    constructor
    · rw [← parents]
      exact (Finset.mem_filter.mp parent).2
    · rw [← children]
      exact (Finset.mem_filter.mp child).2
  let edges : free.incidence.BondIn native B ↪ M.BondIn hbond L := {
    toFun := fun b => ⟨bonds b.val, retained b⟩
    inj' := by
      intro a b equal
      apply Subtype.ext
      apply bonds.injective
      exact congrArg Subtype.val equal }
  have endpoints (b : free.incidence.BondIn native B) :
      (M.inducedBondMultigraph hbond L).endpoints (edges b) =
        Sym2.map vertices ((free.incidence.inducedBondMultigraph native B).endpoints b) := by
    change Sym2.mk ⟨hbond.parentAtom (bonds b.val), _⟩ ⟨hbond.childAtom (bonds b.val), _⟩ =
      Sym2.map vertices (Sym2.mk ⟨native.parentAtom b.val, _⟩ ⟨native.childAtom b.val, _⟩)
    rw [Sym2.map_mk]
    apply congrArg₂ Sym2.mk
    · exact Subtype.ext (parents b.val).symm
    · exact Subtype.ext (children b.val).symm
  have sourceForest : (M.inducedBondMultigraph hbond L).IsForest := by
    apply (M.inducedBondMultigraph hbond L).circuitRank_eq_zero_iff_isForest.mp
    exact (M.inducedBondMultigraph_circuitRank_eq_recollisionNumber hbond L).trans forest
  have nativeForest := p1218_forest_of_embeddings
    (free.incidence.inducedBondMultigraph native B) (M.inducedBondMultigraph hbond L)
    vertices edges endpoints sourceForest
  exact (free.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber native B).symm.trans
    ((free.incidence.inducedBondMultigraph native B).circuitRank_eq_zero_iff_isForest.mpr nativeForest)

/-- The actual retained output has the original UD structure and upper
no-top condition; native forests are proved by exact bond embeddings. -/
theorem p1218_actual_fixed_partition_isUD
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {hbond : data.incidence.BondOrientationWellFormed}
    (U : data.incidence.proposition1217UD)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf U.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf U
    F.incidence.proposition1217IsUDMolecule native W ∧
      F.incidence.NoCTopFixedEndIn W.state W.upper := by
  intro F native W
  obtain ⟨_, noReverse, nativeNoTop, upperDegrees, lowerDegrees⟩ :=
    p1218_actual_fixed_partition_local_invariants data wf regular U ud noTop
  refine ⟨⟨?_, ?_, upperDegrees, lowerDegrees, noReverse⟩, nativeNoTop⟩
  · exact p1218_actual_fixed_forest data wf regular hbond U.state U.upper ud.1
  · exact p1218_actual_fixed_forest data wf regular hbond U.state U.lower ud.2.1

/-- The source lower ov-proper condition survives on the literal lower
partition of the actual free complement after a unique-boundary fixed cut. -/
theorem p1218_actual_fixed_lower_proper
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    :
    let free := generalCutOutputData data wf U.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf U.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf U
    free.incidence.proposition1218StageThreeOvProper native W.state W.lower := by
  classical
  intro free native W
  let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
  have lower {a : free.incidence.Atom} (member : a ∈ W.lower) : (atoms a).val ∈ U.lower :=
    (Finset.mem_filter.mp member).2
  have degree (a : free.incidence.Atom) :
      free.incidence.degreeIn W.state a = data.incidence.degreeIn U.state (atoms a).val := by
    change free.incidence.degreeIn Finset.univ a = _
    have same := p1218_actual_fixed_degree_sdiff data wf regular U.state ∅ a (Finset.notMem_empty _)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using same
  have adjacent (a b : free.incidence.Atom)
      (near : free.incidence.proposition1218OvAdjacentIn W.state a b) :
      data.incidence.proposition1218OvAdjacentIn U.state (atoms a).val (atoms b).val := by
    rcases near with forward | backward
    · exact Or.inl ((p1218_actual_fixed_ovParent_iff data wf regular U.state a b).mp forward)
    · exact Or.inr ((p1218_actual_fixed_ovParent_iff data wf regular U.state b a).mp backward)
  refine ⟨p1218_actual_fixed_forest data wf regular hbond U.state U.lower proper.1, ?_, ?_⟩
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

end Boltzmann.Molecule.RawIncidence
