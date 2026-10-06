module

public import Boltzmann.Molecule.ActualLayerRawRecollisionTransport
public import Boltzmann.Molecule.Cutting.RefinedLayers

/-!
# Literal selected thin fibers of an actual temporal layer cut

Definition12.8 and Proposition12.9(3)--(5), proof Parts2--3. A given index on
the SAME actual temporal cut names a selected atom fiber on the original raw
molecule. The two INDUCED bond multigraphs are isomorphic: literal bond names,
both endpoint slots, and all component/rank data are retained. The construction
restricts the actual naming/ParentVia proof used by
ActualLayerRawRecollisionTransport, not its whole-layer scalar conclusion.

No index validity, forest, fullness, component cap or graph alignment is an
input. This is only the per-fiber bridge needed by the final thin consumer;
it constructs no deletion/target, global layer enumeration, zero/root law or
error-source result. Empty selected atom sets need no chosen atom, and no
empty particle line is removed from either actual molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerThinFiberTransport

open Classical Boltzmann.Combinatorics

noncomputable section

/-- Name one cut-index fiber on the ORIGINAL raw atom carrier, using the
inverse of the actual temporal-cut atom equivalence. -/
def namedThinFiber (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (index : (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (k : ℕ) : Finset data.incidence.Atom := by
  classical
  exact (Finset.univ.filter fun atom => index atom = k).image
    (fun atom => ((data.layerCutAtomEquivIdentity layer).symm atom).1)

/-- The named raw fiber has exactly the given index on each literal layer
atom. This is the membership bridge to a later global raw thin-layer view. -/
theorem mem_namedThinFiber_iff (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (index : (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (k : ℕ) (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    atom.1 ∈ namedThinFiber data wf layer index k ↔
      index (data.layerCutAtomEquivIdentity layer atom) = k := by
  classical
  unfold namedThinFiber
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨target, member, same⟩
    have sameLayer : (data.layerCutAtomEquivIdentity layer).symm target = atom :=
      Subtype.ext same
    have named := congrArg (data.layerCutAtomEquivIdentity layer) sameLayer
    have equal : target = data.layerCutAtomEquivIdentity layer atom := by
      simpa only [Equiv.apply_symm_apply] using named
    rw [← equal]
    exact (Finset.mem_filter.mp member).2
  · intro member
    exact ⟨data.layerCutAtomEquivIdentity layer atom,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, member⟩,
      congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).symm_apply_apply atom)⟩

private theorem c2657_fiber_subset (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (index : (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ) (k : ℕ) :
    namedThinFiber data wf layer index k ⊆ data.layers.atomsAt layer := by
  classical
  intro atom member
  obtain ⟨target, _, same⟩ := Finset.mem_image.mp member
  rw [← same]
  exact ((data.layerCutAtomEquivIdentity layer).symm target).2

/-- Carrier-exact induced multigraph transport for one selected cut-index
fiber. Every bond is mapped by the actual retained-edge name and decoded by
its two actual endpoints; parallel bond identities are never collapsed. -/
def layerCutThinFiberBondGraphIso (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (index : (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ) (k : ℕ) :
    FiniteUndirectedMultigraphIso
      (data.incidence.inducedBondMultigraph wf.bondOrientation
        (namedThinFiber data wf layer index k))
      ((data.layerCutMoleculeData wf layer).incidence.inducedBondMultigraph
        (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation
        (Finset.univ.filter fun atom => index atom = k)) := by
  classical
  let M := data.incidence
  let N := (data.layerCutMoleculeData wf layer).incidence
  let orientation := wf.bondOrientation
  let targetOrientation := (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation
  let selected := namedThinFiber data wf layer index k
  let targetSelected : Finset N.Atom := Finset.univ.filter fun atom => index atom = k
  let lift (atom : M.AtomIn selected) : M.AtomIn (data.layers.atomsAt layer) :=
    ⟨atom.1, c2657_fiber_subset data wf layer index k atom.2⟩
  let vertices : M.AtomIn selected ≃ N.AtomIn targetSelected := {
    toFun := fun atom => ⟨data.layerCutAtomEquivIdentity layer (lift atom), by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,
        (mem_namedThinFiber_iff data wf layer index k (lift atom)).mp atom.2⟩⟩
    invFun := fun atom => ⟨((data.layerCutAtomEquivIdentity layer).symm atom.1).1, by
      apply (mem_namedThinFiber_iff data wf layer index k
        ((data.layerCutAtomEquivIdentity layer).symm atom.1)).mpr
      rw [Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp atom.2).2⟩
    left_inv := fun atom => Subtype.ext
      (congrArg (fun source : M.AtomIn (data.layers.atomsAt layer) => source.1)
        ((data.layerCutAtomEquivIdentity layer).symm_apply_apply (lift atom)))
    right_inv := fun atom => Subtype.ext
      ((data.layerCutAtomEquivIdentity layer).apply_symm_apply atom.1) }
  let parent (bond : M.BondIn orientation selected) : M.AtomIn selected :=
    ⟨orientation.parentAtom bond.1, (M.mem_bondsWithin orientation selected bond.1).mp bond.2 |>.1⟩
  let child (bond : M.BondIn orientation selected) : M.AtomIn selected :=
    ⟨orientation.childAtom bond.1, (M.mem_bondsWithin orientation selected bond.1).mp bond.2 |>.2⟩
  have originalVia (bond : M.BondIn orientation selected) :
      M.ParentVia bond.1.1 (parent bond).1 (child bond).1 :=
    orientation.parentVia_endpoints bond.1
  let retained (bond : M.BondIn orientation selected) : data.LayerIncidentEdge layer :=
    ⟨bond.1.1, by
      obtain ⟨port, atomEq, _sideEq, edgeEq⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp (originalVia bond).2.1
      exact ⟨port, edgeEq, by rw [atomEq]; exact (lift (parent bond)).2⟩⟩
  have namedVia (bond : M.BondIn orientation selected) :
      N.ParentVia (data.layerCutEdgeEquivIdentity layer (Sum.inl (retained bond)))
        (data.layerCutAtomEquivIdentity layer (lift (parent bond)))
        (data.layerCutAtomEquivIdentity layer (lift (child bond))) :=
    (data.layerCutRawIncidence_parentVia_naming_iff wf layer
      (data.layerCutInitialLinkCount layer) (retained bond)
      (lift (parent bond)) (lift (child bond))).mpr (originalVia bond)
  let namedBond (bond : M.BondIn orientation selected) : N.BondEdge :=
    ⟨data.layerCutEdgeEquivIdentity layer (Sum.inl (retained bond)), (namedVia bond).1⟩
  have parentEq (bond : M.BondIn orientation selected) :
      targetOrientation.parentAtom (namedBond bond) = (vertices (parent bond)).1 :=
    (targetOrientation.eq_parentAtom_of_parentVia (namedVia bond)).symm
  have childEq (bond : M.BondIn orientation selected) :
      targetOrientation.childAtom (namedBond bond) = (vertices (child bond)).1 :=
    (targetOrientation.eq_childAtom_of_parentVia (namedVia bond)).symm
  let edgeMap (bond : M.BondIn orientation selected) : N.BondIn targetOrientation targetSelected :=
    ⟨namedBond bond, (N.mem_bondsWithin targetOrientation targetSelected (namedBond bond)).mpr
      ⟨by rw [parentEq]; exact (vertices (parent bond)).2,
       by rw [childEq]; exact (vertices (child bond)).2⟩⟩
  have injective : Function.Injective edgeMap := by
    intro first second equal
    have named := congrArg
      (fun bond : N.BondIn targetOrientation targetSelected => bond.1.1) equal
    have same : retained first = retained second :=
      Sum.inl.inj ((data.layerCutEdgeEquivIdentity layer).injective named)
    exact Subtype.ext (Subtype.ext
      (congrArg (fun edge : data.LayerIncidentEdge layer => edge.1) same))
  have surjective : Function.Surjective edgeMap := by
    intro bond
    obtain ⟨edge, decoded, via⟩ := data.layerCutRawIncidence_parentVia_decode
      wf layer (data.layerCutInitialLinkCount layer) bond.1.1
      (targetOrientation.parentAtom bond.1) (targetOrientation.childAtom bond.1)
      (targetOrientation.parentVia_endpoints bond.1)
    let originalBond : M.BondEdge := ⟨edge.1, via.1⟩
    have parentOriginal :
        ((data.layerCutAtomEquivIdentity layer).symm
          (targetOrientation.parentAtom bond.1)).1 = orientation.parentAtom originalBond :=
      orientation.eq_parentAtom_of_parentVia via
    have childOriginal :
        ((data.layerCutAtomEquivIdentity layer).symm
          (targetOrientation.childAtom bond.1)).1 = orientation.childAtom originalBond :=
      orientation.eq_childAtom_of_parentVia via
    have targetMembers := (N.mem_bondsWithin targetOrientation targetSelected bond.1).mp bond.2
    have member : originalBond ∈ M.bondsWithin orientation selected := by
      apply (M.mem_bondsWithin orientation selected originalBond).mpr
      constructor
      · rw [← parentOriginal]
        exact (vertices.symm ⟨targetOrientation.parentAtom bond.1, targetMembers.1⟩).2
      · rw [← childOriginal]
        exact (vertices.symm ⟨targetOrientation.childAtom bond.1, targetMembers.2⟩).2
    let original : M.BondIn orientation selected := ⟨originalBond, member⟩
    refine ⟨original, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have retainedEq : retained original = edge := Subtype.ext rfl
    change data.layerCutEdgeEquivIdentity layer (Sum.inl (retained original)) = bond.1.1
    rw [retainedEq]
    have named := congrArg (data.layerCutEdgeEquivIdentity layer) decoded
    rw [Equiv.apply_symm_apply] at named
    exact named.symm
  refine {
    vertexEquiv := vertices
    edgeEquiv := Equiv.ofBijective edgeMap ⟨injective, surjective⟩
    endpoints_map := ?_ }
  intro bond
  change Sym2.mk _ _ = Sym2.map vertices (Sym2.mk (parent bond) (child bond))
  rw [Sym2.map_mk]
  exact congrArg₂ Sym2.mk (Subtype.ext (parentEq bond)) (Subtype.ext (childEq bond))

/-- The raw named fiber and the SAME selected cut fiber have equal INTEGER
recollision number, by their full induced bond multigraph isomorphism. -/
theorem layerCutThinFiber_recollisionNumber_eq
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (index : (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ) (k : ℕ) :
    data.incidence.recollisionNumber wf.bondOrientation (namedThinFiber data wf layer index k) =
      (data.layerCutMoleculeData wf layer).incidence.recollisionNumber
        (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation
        (Finset.univ.filter fun atom => index atom = k) := by
  exact (data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber
    wf.bondOrientation _).symm.trans
      ((layerCutThinFiberBondGraphIso data wf layer index k).circuitRank_eq.trans
        ((data.layerCutMoleculeData wf layer).incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber
          (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation _))

/-- Exact connected-component counts of the two selected ATOM fibers.
This does not identify atom-free complete edge components with atom classes. -/
theorem layerCutThinFiber_bondComponentNumber_eq
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (index : (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ) (k : ℕ) :
    data.incidence.bondComponentNumber (namedThinFiber data wf layer index k) =
      (data.layerCutMoleculeData wf layer).incidence.bondComponentNumber
        (Finset.univ.filter fun atom => index atom = k) := by
  let componentEquiv :=
    (data.incidence.inducedBondMultigraphComponentEquiv wf.bondOrientation
      (namedThinFiber data wf layer index k)).symm.trans
      ((layerCutThinFiberBondGraphIso data wf layer index k).componentEquiv.trans
        ((data.layerCutMoleculeData wf layer).incidence.inducedBondMultigraphComponentEquiv
          (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation
          (Finset.univ.filter fun atom => index atom = k)))
  simp only [RawIncidence.bondComponentNumber, Fintype.card_eq_nat_card]
  exact Nat.card_congr componentEquiv

/-- Forest transport on the SAME named thin fiber in both directions. -/
theorem layerCutThinFiber_isForestIn_iff
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (index : (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ) (k : ℕ) :
    data.incidence.IsForestIn wf.bondOrientation (namedThinFiber data wf layer index k) ↔
      (data.layerCutMoleculeData wf layer).incidence.IsForestIn
        (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation
        (Finset.univ.filter fun atom => index atom = k) := by
  unfold RawIncidence.IsForestIn
  rw [layerCutThinFiber_recollisionNumber_eq]

end

end Boltzmann.Molecule.ActualLayerThinFiberTransport
