module

public import Boltzmann.Molecule.Cutting.ToyCutInitialSelection
public import Boltzmann.Molecule.Cutting.ToyCutStateReaders
public import Boltzmann.Molecule.Cutting.ToyCutStateLayers
public import Boltzmann.Molecule.Cutting.ToyGoodnessCarriers

/-!
# The actual first free output on its original free-piece carrier

Specialize the public current-state free map at the original initial map.
The same map retains the literal original source reader and atom layers.
Its edge map is only an embedding; no inverse all-edge reader is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

private def normalizeFreeMap (M : RawIncidence) (A : Finset M.Atom)
    {N : RawIncidence} (map : (M.toyRefinementPiece Finset.univ A).ToyCutIncidenceMap N) :
    (M.toyFreePiece A).ToyCutIncidenceMap N where
  atoms := map.atoms
  ports := map.ports
  edges := map.edges
  atomKind := map.atomKind
  portAtom := map.portAtom
  portSide := map.portSide
  portEdge := map.portEdge
  edgeForm e := by
    classical
    have h := map.edgeForm e
    change _ = if M.SegmentIntact Finset.univ _ then _ else _ at h
    simpa only [M.segmentIntact_univ, ite_eq_left] using h

private def initialFreeMapPackage (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) : Type :=
    { map : (data.incidence.toyRefinementPiece Finset.univ A).ToyCutIncidenceMap
        (data.toyCutOutput hdata B true).incidence //
      (∀ (d : ℕ) (p : (data.incidence.toyFreePiece A).Port)
        (z : Definition73AllEdgeRealAssociatedVariables d data.incidence),
        (data.toyCutOutputReader hdata B true d z).1
          ((data.toyCutOutput hdata B true).incidence.portEdge (map.ports p)) =
          z.1 (data.incidence.portEdge (data.incidence.toyFreePortEquiv A p).val) ∧
        (data.toyCutOutputReader hdata B true d z).2
          ((data.toyCutOutput hdata B true).incidence.portAtom (map.ports p)) =
          z.2 (data.incidence.portAtom (data.incidence.toyFreePortEquiv A p).val)) ∧
      (∀ a : (data.incidence.toyFreePiece A).Atom,
        ((data.toyCutOutput hdata B true).layers.atomLayer (map.atoms a)).val =
          (data.layers.atomLayer (data.incidence.toyFreeAtomEquiv A a).val).val) }

private def initialFreeMapData (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    initialFreeMapPackage data hdata A A := by
  let M := data.incidence
  let B := M.toyCutStateSelection (data := data) Finset.univ M.toyCutInitialStateMap A
  have result : initialFreeMapPackage data hdata A B := by
    refine ⟨M.toyCutStateFreeMap Finset.univ M.toyCutInitialStateMap
      hdata.linePathWellFormed hC hdata A (Finset.subset_univ _), ?_, ?_⟩
    · intro d p z
      exact M.toyCutStateFreeMap_reader_port Finset.univ M.toyCutInitialStateMap
        d id (by intro q w; exact ⟨rfl, rfl⟩) hdata.linePathWellFormed hC hdata
        A (Finset.subset_univ _) p z
    · intro a
      exact M.toyCutStateFreeMap_atomLayer Finset.univ data.layers
        M.toyCutInitialStateMap hdata.linePathWellFormed hC hdata (by intro b; rfl)
        A (Finset.subset_univ _) a
  exact cast (congrArg (initialFreeMapPackage data hdata A)
    (data.toyCutInitialStateSelection_eq A)) result

/-- The existing public free-state map, at the original initial state,
reads the literal original free-piece incidence into the actual free output. -/
def toyCutInitialFreeMap (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    (data.incidence.toyFreePiece A).ToyCutIncidenceMap
      (data.toyCutOutput hdata A true).incidence :=
  normalizeFreeMap data.incidence A (initialFreeMapData data hdata hC A).val

/-- The first free output reads the phase and time of the same original port. -/
theorem toyCutInitialFreeMap_reader_port (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) (d : ℕ)
    (p : (data.incidence.toyFreePiece A).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.toyCutOutputReader hdata A true d z).1
      ((data.toyCutOutput hdata A true).incidence.portEdge
        ((data.toyCutInitialFreeMap hdata hC A).ports p)) =
      z.1 (data.incidence.portEdge (data.incidence.toyFreePortEquiv A p).val) ∧
    (data.toyCutOutputReader hdata A true d z).2
      ((data.toyCutOutput hdata A true).incidence.portAtom
        ((data.toyCutInitialFreeMap hdata hC A).ports p)) =
      z.2 (data.incidence.portAtom (data.incidence.toyFreePortEquiv A p).val) :=
  (initialFreeMapData data hdata hC A).property.1 d p z

/-- The first free output keeps the natural layer value of its original atom. -/
theorem toyCutInitialFreeMap_atomLayer (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom)
    (a : (data.incidence.toyFreePiece A).Atom) :
    ((data.toyCutOutput hdata A true).layers.atomLayer
      ((data.toyCutInitialFreeMap hdata hC A).atoms a)).val =
      (data.layers.atomLayer (data.incidence.toyFreeAtomEquiv A a).val).val :=
  (initialFreeMapData data hdata hC A).property.2 a

/-- Start an original free-piece run on that same actual free output. -/
def toyCutInitialFreeStateMap (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    ((data.incidence.toyFreePiece A).toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap
      (data.toyCutOutput hdata A true).incidence :=
  (data.incidence.toyFreePiece A).toyCutInitialStateMap.trans
    (data.toyCutInitialFreeMap hdata hC A)

/-- The free-piece initial prototype still reads from the original molecule,
without inverting its edge embedding into the actual output. -/
theorem toyCutInitialFreeStateMap_reader_port (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (A : Finset data.incidence.Atom) (d : ℕ)
    (p : ((data.incidence.toyFreePiece A).toyRefinementPiece Finset.univ Finset.univ).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.toyCutOutputReader hdata A true d z).1
      ((data.toyCutOutput hdata A true).incidence.portEdge
        ((data.toyCutInitialFreeStateMap hdata hC A).ports p)) =
      (data.incidence.toyFreeAssociatedReader d A z).1
        ((data.incidence.toyFreePiece A).portEdge
          ((data.incidence.toyFreePiece A).toyFreePortEquiv Finset.univ p).val) ∧
    (data.toyCutOutputReader hdata A true d z).2
      ((data.toyCutOutput hdata A true).incidence.portAtom
        ((data.toyCutInitialFreeStateMap hdata hC A).ports p)) =
      (data.incidence.toyFreeAssociatedReader d A z).2
        ((data.incidence.toyFreePiece A).portAtom
          ((data.incidence.toyFreePiece A).toyFreePortEquiv Finset.univ p).val) := by
  have h := data.toyCutInitialFreeMap_reader_port hdata hC A d
    ((data.incidence.toyFreePiece A).toyCutInitialStateMap.ports p) z
  simpa only [toyCutInitialFreeStateMap, RawIncidence.ToyCutIncidenceMap.trans,
    Equiv.trans_apply, RawIncidence.toyCutInitialStateMap_port,
    RawIncidence.toyFreeAssociatedReader_port, RawIncidence.toyFreeAssociatedReader_time,
    RawIncidence.toyFreePiece_portAtom] using h

/-- The initial free-piece state uses its inherited original layer reader. -/
theorem toyCutInitialFreeStateMap_atomLayer (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (A : Finset data.incidence.Atom)
    (a : ((data.incidence.toyFreePiece A).toyRefinementPiece Finset.univ Finset.univ).Atom) :
    ((data.toyCutOutput hdata A true).layers.atomLayer
      ((data.toyCutInitialFreeStateMap hdata hC A).atoms a)).val =
      ((data.incidence.toyFreeLayerReaders data.layers A).atomLayer
        ((data.incidence.toyFreePiece A).toyFreeAtomEquiv Finset.univ a).val).val := by
  exact data.toyCutInitialFreeMap_atomLayer hdata hC A
    ((data.incidence.toyFreePiece A).toyCutInitialStateMap.atoms a)

end
end Boltzmann.Molecule.MoleculeData
