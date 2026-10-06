module

public import Boltzmann.Molecule.Cutting.ToyCutStateTransition
public import Boltzmann.Molecule.Cutting.ToyCutReaderReline
public import Boltzmann.Molecule.Cutting.ToyGoodnessRefinement

/-!
# Goodness at the actual current cut state

A supplied current state map preserves the original atom layers and every
original port's phase and event time. Its back-reader therefore agrees with
the original refinement reader on the same source coordinates. The existing
relining and nested-refinement theorems identify goodness on the entire image
of that source support. This is a local equivalence, not a complete execution
or a new goodness assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (d : ℕ)
  (reader : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence)
  (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M),
    (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
    (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv S p).val))

include hReader in
private theorem back_reader (hdata : data.WellFormed) :
    toyRelineAssociatedReader stateMap.atoms stateMap.edges d ∘ reader =
      M.toyFreeAssociatedReader d S := by
  have hedge (e : (M.toyRefinementPiece S S).Edge) :
      ∃ p : (M.toyRefinementPiece S S).Port,
        (M.toyRefinementPiece S S).portEdge p = e := by
    obtain ⟨p, hpS, hpe⟩ := (M.mem_toyFreePieceEdges S _).mp (M.toyFreeEdgeEquiv S e).2
    let q := (M.toyFreePortEquiv S).symm
      ⟨p, (M.mem_toyFreePiecePorts S p).mpr hpS⟩
    refine ⟨q, M.toyFreeEdge_injective S ?_⟩
    simpa only [toyRefinementPiece, M.toyFreePiece_portEdge, q,
      Equiv.apply_symm_apply] using hpe
  have hatom (a : (M.toyRefinementPiece S S).Atom) :
      ∃ p : (M.toyRefinementPiece S S).Port,
        (M.toyRefinementPiece S S).portAtom p = a := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (show 0 < (data.incidence.topPortsAt (stateMap.atoms a)).card by
        rw [hdata.atomsHaveTwoTopPorts]
        decide)
    refine ⟨stateMap.ports.symm q, stateMap.atoms.injective ?_⟩
    rw [← stateMap.portAtom, Equiv.apply_symm_apply]
    exact ((data.incidence.mem_topPortsAt _ _).mp hq).1
  funext z
  apply Prod.ext
  · funext e
    obtain ⟨p, rfl⟩ := hedge e
    change (reader z).1 (stateMap.edges ((M.toyRefinementPiece S S).portEdge p)) =
      z.1 (M.toyFreeEdgeEquiv S ((M.toyRefinementPiece S S).portEdge p)).1
    rw [← stateMap.portEdge]
    exact (hReader p z).1.trans
      (congrArg z.1 (M.toyFreePiece_portEdge S p).symm)
  · funext a
    obtain ⟨p, rfl⟩ := hatom a
    change (reader z).2 (stateMap.atoms ((M.toyRefinementPiece S S).portAtom p)) =
      z.2 (M.toyFreeAtomEquiv S ((M.toyRefinementPiece S S).portAtom p)).1
    rw [← stateMap.portAtom]
    exact (hReader p z).2.trans
      (congrArg z.2 (M.toyFreePiece_portAtom S p).symm)

include hReader in
/-- Goodness of the canonical actual `C ⊆ T ⊆ S` piece on the image of the
same original support is equivalent to the original state-relative goodness.
Ordinary actual well-formedness supplies a port at each atom for the complete
reader identity; no target goodness or output carrier is postulated. -/
theorem toyCutState_goodThirtyThree (hdata : data.WellFormed)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (layers : LayerData M)
    (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (T C : Finset M.Atom) (hTS : T ⊆ S) (hCT : C ⊆ T) :
    data.incidence.ToyGoodThirtyThree data.layers d epsilon (reader '' support)
        (M.toyCutStateSelection S stateMap T) (M.toyCutStateSelection S stateMap C) ↔
      M.ToyGoodThirtyThree layers d epsilon support T C := by
  have hdiff : S \ (S \ T) = T := Finset.sdiff_sdiff_eq_self hTS
  have hsub : C ⊆ S \ (S \ T) := by simpa only [hdiff] using hCT
  have hnested := M.toyRefinementPiece_nested_goodThirtyThree hpath hC
    layers d epsilon support (S := S) (A := S) (B := S \ T) (C := C)
    (Finset.Subset.refl S) Finset.sdiff_subset hsub
  rw [hdiff] at hnested
  have hR := M.toyRefinementPiece_isCMolecule hC S S
  have hN := stateMap.isCMolecule hR
  have hrel := toyReline_goodThirtyThree stateMap.atoms stateMap.ports stateMap.edges
    hR hN stateMap.portAtom stateMap.portSide stateMap.portEdge stateMap.edgeForm
    (M.toyRefinementLayerReaders layers S S) data.layers hLayer d epsilon
    (reader '' support) (M.toyRefinementAtoms S T) (M.toyRefinementAtoms S C)
  have hr := back_reader M S stateMap d reader hReader hdata
  rw [Set.image_image] at hrel
  change _ ↔ (M.toyRefinementPiece S S).ToyGoodThirtyThree
    (M.toyRefinementLayerReaders layers S S) d epsilon
    ((toyRelineAssociatedReader stateMap.atoms stateMap.edges d ∘ reader) '' support)
    (M.toyRefinementAtoms S T) (M.toyRefinementAtoms S C) at hrel
  rw [hr] at hrel
  exact hrel.trans hnested

end
end Boltzmann.Molecule.RawIncidence
