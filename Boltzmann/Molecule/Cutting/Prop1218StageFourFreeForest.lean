module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeBondEmbedding
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreePartition
public import Boltzmann.Combinatorics.FiniteMultigraphForestReflection

/-!
# Forests and UD structure on the actual Stage 4 free complement

The actual bond and atom injections preserve both endpoints and all edge
identities. Restrict the original ranked forest certificate to the image
of those edges, then use the existing exact-edge forest reflection theorem.
Together with the native partition, direction and degree laws this proves
the complete UD predicate on the genuinely new free-output carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics MoleculeData.GeneralCutComponents

/-- A literal vertex and edge injection preserving endpoints reflects a forest. -/
theorem p1218_forest_of_embeddings
    {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (source : FiniteUndirectedMultigraph V E) (target : FiniteUndirectedMultigraph W F)
    (vertices : V ↪ W) (edges : E ↪ F)
    (endpoints : ∀ e, target.endpoints (edges e) = Sym2.map vertices (source.endpoints e))
    (forest : target.IsForest) : source.IsForest := by
  classical
  letI : Fintype (Set.range edges) := Fintype.ofFinite _
  let retained : FiniteUndirectedMultigraph W (Set.range edges) :=
    ⟨fun e => target.endpoints e.val⟩
  let certificate := FiniteUndirectedMultigraph.rankedForestCertificateOfForest target forest
  have retainedForest : retained.IsForest := by
    apply retained.isForest_of_rankedCertificate
    exact {
      rank := certificate.rank
      edgeParent := fun e => certificate.edgeParent e.val
      edgeChild := fun e => certificate.edgeChild e.val
      connects := fun e => certificate.connects e.val
      rank_decreases := fun e => certificate.rank_decreases e.val
      edgeChild_injective := fun _ _ equal => Subtype.ext (certificate.edgeChild_injective equal) }
  exact FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv_reverse
    source retained vertices (Equiv.ofInjective edges edges.injective) endpoints retainedForest

/-- A forest in any original atom subset stays a forest on its actual
retained free-output atoms after a unique-boundary fixed cut. -/
theorem p1218_stageFour_free_forest
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (S : Finset data.incidence.Atom) (forest : data.incidence.IsForestIn hbond S) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    free.incidence.IsForestIn native (Finset.univ.filter (fun a => (atoms a).val ∈ S)) := by
  classical
  intro free native atoms
  let M := data.incidence
  let B : Finset free.incidence.Atom := Finset.univ.filter (fun a => (atoms a).val ∈ S)
  obtain ⟨bonds, parents, children, _⟩ := p1218_stageFour_free_bond_embedding data wf hbond A boundary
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

/-- The complete original UD structure and upper no-top condition survive
on the actual standalone free complement after a unique-boundary upper
fixed cut. No native forest, direction or degree certificate is assumed. -/
theorem p1218_stageFour_free_partition_isUD
    (data : MoleculeData) (wf : data.WellFormed)
    {hbond : data.incidence.BondOrientationWellFormed}
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.proposition1217IsUDMolecule native W ∧
      free.incidence.NoCTopFixedEndIn W.state W.upper := by
  classical
  intro free native W
  obtain ⟨_, noReverse, nativeNoTop, upperDegrees, lowerDegrees, _⟩ :=
    p1218_stageFour_free_partition_direction_degrees data wf U whole ud noTop A inside
  refine ⟨⟨?_, ?_, upperDegrees, lowerDegrees, noReverse⟩, nativeNoTop⟩
  · exact p1218_stageFour_free_forest data wf hbond A boundary U.upper ud.1
  · exact p1218_stageFour_free_forest data wf hbond A boundary U.lower ud.2.1

end Boltzmann.Molecule.RawIncidence
