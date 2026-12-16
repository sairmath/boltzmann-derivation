module

public import Boltzmann.Molecule.Cutting.ToyCutStateGoodness
public import Boltzmann.Molecule.Cutting.ToyCutStateShapes
public import Boltzmann.Molecule.Cutting.ToyCutOperationSecondGoodness

/-!
# Uniform goodness on the actual outputs of a cut

Every subsequent state and selected subpiece is decoded through the existing
atom maps. Nested refinement then reads the original state with exactly the
same removed atoms. Goodness is inherited on the literal image of the original
support; no independent output support or new goodness premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The original uniform goodness premise applies to every nested piece of
an existing refinement, including inherited fixed boundaries. The state and
piece are recovered by their explicit original atom identities. -/
theorem toyRefinementPiece_allThirtyThreeGood (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (layers : LayerData M) (S A : Finset M.Atom) (hAS : A ⊆ S)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    (M.toyRefinementPiece S A).ToyAllThirtyThreeGood
      (M.toyRefinementLayerReaders layers S A) d epsilon
      (M.toyFreeAssociatedReader d A '' support) := by
  intro T C hCT hshape
  let decode := fun a : (M.toyFreePiece A).Atom => (M.toyFreeAtomEquiv A a).1
  let T' := T.image decode
  let C' := C.image decode
  have hTA : T' ⊆ A := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (M.toyFreeAtomEquiv A b).2
  have hCA : C' ⊆ A := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (M.toyFreeAtomEquiv A b).2
  have hCT' : C' ⊆ T' := Finset.image_subset_image hCT
  have ht := (M.toyRefinementAtoms_eq_iff hTA T).mpr rfl
  have hc := (M.toyRefinementAtoms_eq_iff hCA C).mpr rfl
  have hdiff : A \ (A \ T') = T' := Finset.sdiff_sdiff_eq_self hTA
  have hsub : C' ⊆ A \ (A \ T') := hdiff.symm ▸ hCT'
  have hs := M.toyRefinementPiece_nested_thirtyThree hpath hC hAS
    (B := A \ T') Finset.sdiff_subset hsub
  have hg := M.toyRefinementPiece_nested_goodThirtyThree hpath hC layers d epsilon
    support hAS (B := A \ T') Finset.sdiff_subset hsub
  rw [hdiff, ht, hc] at hs hg
  exact hg.mpr (hgood (S \ (A \ T')) C'
    (hsub.trans (Finset.sdiff_subset_sdiff hAS (Finset.Subset.refl _))) (hs.mp hshape))

/-- Uniform goodness transfers through a supplied actual fixed-state map.
The exact same reader and its support image are used at every subpiece. -/
theorem toyCutState_allThirtyThreeGood (M : RawIncidence) (S : Finset M.Atom)
    {data : MoleculeData}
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
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (layers : LayerData M)
    (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    data.incidence.ToyAllThirtyThreeGood data.layers d epsilon (reader '' support) := by
  intro T C hCT hshape
  let decode := fun a : data.incidence.Atom =>
    (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).1
  let T' := T.image decode
  let C' := C.image decode
  have hTS : T' ⊆ S := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (M.toyFreeAtomEquiv S (stateMap.atoms.symm b)).2
  have hCS : C' ⊆ S := (Finset.image_subset_image hCT).trans hTS
  have hdecode : Function.Injective decode := fun a b h =>
    stateMap.atoms.symm.injective (M.toyFreeAtom_injective S h)
  have heq (Q : Finset data.incidence.Atom) (hQS : Q.image decode ⊆ S) :
      M.toyCutStateSelection S stateMap (Q.image decode) = Q := by
    apply Finset.image_injective hdecode
    exact M.toyCutStateSelection_original S stateMap (Q.image decode) hQS
  have ht := heq T hTS
  have hc := heq C hCS
  have hs := M.toyCutState_thirtyThree S stateMap hpath hC T' C'
    hTS (Finset.image_subset_image hCT)
  have hg := M.toyCutState_goodThirtyThree S stateMap d reader hReader hdata hpath hC
    layers hLayer epsilon support T' C' hTS (Finset.image_subset_image hCT)
  rw [ht, hc] at hs hg
  exact hg.mpr (hgood T' C' (Finset.image_subset_image hCT) (hs.mp hshape))

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem free_uniform (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    (data.toyCutOutput hdata A true).incidence.ToyAllThirtyThreeGood
      (data.toyCutOutput hdata A true).layers d epsilon
      (data.toyCutOutputReader hdata A true d '' support) := by
  let M := data.incidence
  have hr := M.toyRefinementPiece_allThirtyThreeGood hdata.linePathWellFormed hC
    data.layers Finset.univ A (Finset.subset_univ _) d epsilon support hgood
  have hf : (M.toyFreePiece A).ToyAllThirtyThreeGood
      (M.toyFreeLayerReaders data.layers A) d epsilon
      (M.toyFreeAssociatedReader d A '' support) := by
    let R := M.toyRefinementPiece Finset.univ A
    let F := M.toyFreePiece A
    have hform : ∀ e : R.Edge, F.edgeForm e = R.edgeForm e := by
      intro e
      change _ = if M.SegmentIntact Finset.univ _ then _ else _
      rw [ite_eq_left (M.segmentIntact_univ _)]
    have ht := RawIncidence.toyReline_allThirtyThreeGood
      (M := R) (N := F) (Equiv.refl _) (Equiv.refl _) (Function.Embedding.refl _)
      (M.toyRefinementPiece_isCMolecule hC Finset.univ A) (M.toyFreePiece_isCMolecule hC A)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hform
      (M.toyRefinementLayerReaders data.layers Finset.univ A)
      (M.toyFreeLayerReaders data.layers A) (fun _ => rfl) d epsilon
      (M.toyFreeAssociatedReader d A '' support)
    have hid : RawIncidence.toyRelineAssociatedReader
        (M := R) (N := F) (Equiv.refl _) (Function.Embedding.refl _) d = id := rfl
    rw [hid, Set.image_id] at ht
    exact ht.mpr hr
  have ht := M.toyCutOutputFree_allThirtyThreeGood A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    data.layers (fun _ => rfl) hC d epsilon
    (data.toyCutOutputReader hdata A true d '' support)
  have hreader : RawIncidence.toyRelineAssociatedReader
      (M.toyCutOutputFreeAtomEquiv A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
      (M.toyCutOutputFreeEdgeEmbedding A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)) d ∘
        data.toyCutOutputReader hdata A true d = M.toyFreeAssociatedReader d A := by
    funext z
    apply Prod.ext
    · funext e
      exact congrArg z.1 (congrArg Prod.fst
        (M.toyCutOutputFreeEdgeEmbedding_decode A (data.toyCutLayers hdata A)
          (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) e))
    · funext a
      exact congrArg z.2 (M.toyCutOutputFreeAtomEquiv_decode A
        (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
        (data.toyCutData_wellFormed hdata A) a)
  apply ht.mpr
  rw [Set.image_image]
  change M.toyFreePiece A |>.ToyAllThirtyThreeGood
    (M.toyFreeLayerReaders data.layers A) d epsilon
    ((RawIncidence.toyRelineAssociatedReader _ _ d ∘
      data.toyCutOutputReader hdata A true d) '' support)
  rw [hreader]
  exact hf

private theorem fixed_uniform (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    (data.toyCutOutput hdata A false).incidence.ToyAllThirtyThreeGood
      (data.toyCutOutput hdata A false).layers d epsilon
      (data.toyCutOutputReader hdata A false d '' support) := by
  apply data.incidence.toyCutState_allThirtyThreeGood Aᶜ
    (data.toyCutFixedStateMap hdata hC A) d (data.toyCutOutputReader hdata A false d)
    (hdata := data.toyCutOutput_wellFormed hdata A false)
    (hpath := hdata.linePathWellFormed) (hC := hC) (layers := data.layers)
    (epsilon := epsilon) (support := support) (hgood := hgood)
  · intro p z
    have h := data.toyCutOutputReader_port hdata A false d z
      ((data.toyCutFixedStateMap hdata hC A).ports p)
    have hp := data.incidence.toyCutOutputFixed_port_decode A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A) p
    exact ⟨h.1.trans (congrArg (fun q => z.1 (data.incidence.portEdge q)) hp),
      h.2.trans (congrArg (fun q => z.2 (data.incidence.portAtom q)) hp)⟩
  · intro a
    rw [data.toyCutOutput_atomLayer]
    exact congrArg (fun b => (data.layers.atomLayer b).1)
      (data.incidence.toyCutOutputFixed_atom_decode A
        (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
        (data.toyCutData_wellFormed hdata A) a)

/-- Both actual outputs inherit uniform Definition 9.4 goodness from the
same original support. This includes all future state-relative selections
within the free output and within the fixed remainder. -/
theorem toyCutOutput_allThirtyThreeGood (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) (side : Bool)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    (data.toyCutOutput hdata A side).incidence.ToyAllThirtyThreeGood
      (data.toyCutOutput hdata A side).layers d epsilon
      (data.toyCutOutputReader hdata A side d '' support) := by
  cases side
  · exact fixed_uniform data hdata hC A d epsilon support hgood
  · exact free_uniform data hdata hC A d epsilon support hgood

/-- A second cut is performed in the actual first fixed remainder. Both
second outputs are uniformly good on their composed image of the same
original support; no disjointness is needed for this goodness implication. -/
theorem toyCutSecondOutput_allThirtyThreeGood (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (A B : Finset data.incidence.Atom) (side : Bool) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    (data.toyCutSecondOutput hdata A B side).incidence.ToyAllThirtyThreeGood
      (data.toyCutSecondOutput hdata A B side).layers d epsilon
      (data.toyCutSecondOutputReader hdata A B side d '' support) := by
  rw [data.toyCutSecondOutputReader_image]
  exact (data.toyCutOutput hdata A false).toyCutOutput_allThirtyThreeGood
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    (data.toyCutRemainingSelection hdata A B) side d epsilon
    (data.toyCutOutputReader hdata A false d '' support)
    (data.toyCutOutput_allThirtyThreeGood hdata hC A false d epsilon support hgood)

end
end Boltzmann.Molecule.MoleculeData
