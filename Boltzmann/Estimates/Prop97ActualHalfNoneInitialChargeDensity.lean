module

public import Boltzmann.Estimates.Prop97ActualFreeSparseStopping
public import Boltzmann.Estimates.Prop1217ActualSparseCorrectedInitialChargeCount
public import Boltzmann.Estimates.Prop1217ActualSparsePhysicalReaders
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses

/-!
# SAME-tally half-NONE density on the actual raw sparse cell

The upstream half packet fixes the tally and gives a density bound at every
target physical datum. Read one actual original full-chart representative
of a point in its free-image sparse cell. Prefix/output physical evaluation
and the inherited-link reader preserve that SAME tally datum. The existing
inherited sparse injection then pays the initial charged positions without
changing the raw sparse code, original image or gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sourceData_link_iff (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (first second : data.incidence.BottomEnd) :
    (q97ActualFreeSparseSourceData data D).initialLink first.val second.val ↔
      Sym2.mk first second ∈ data.links.linkPairFinset := by
  constructor
  · rintro ⟨a, b, sameA, sameB, linked⟩
    have aEq : a = first := Subtype.ext sameA
    have bEq : b = second := Subtype.ext sameB
    simpa only [aEq, bEq] using linked
  · intro linked
    exact ⟨first, second, rfl, rfl, linked⟩

private theorem inherited_physical_state_data {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (links : InitialLinkData M)
    (point : Definition73AllEdgeRealAssociatedVariables d M) :
    q1217_inherited_link_splittingData (q1217PhysicalStateData D point) links =
      q1217PhysicalStateData (q1217_inherited_link_splittingData D links) point := rfl

/-- Consume the upstream inherited density certificate on the already
selected SAME tally. Every underfilled RAW sparse cell uses its literal
original full-image context and its actual initial charged positions. -/
theorem actual_half_none_initial_charge_density_at_sparse_threshold
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (k : ℕ)
    (T : (generalCutOutputData (word.target leaf.1)
      (word.trace leaf.1).target_wellFormed A true).incidence.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps,
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsTwo sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThree sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsFour sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let N := word.target leaf.1
    let wf : N.WellFormed := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let _wfF : F.WellFormed := generalCutOutputData_wellFormed N wf A true
    let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) sourceD
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let R : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N wf A true d ∘ (word.trace leaf.1).stateTransport) '' originalBase
    let splitting := q1217ActualSparseWitnessSplitting freeD T k
    let cell := fun index : Fin splitting.numCases =>
      R ∩ {state | splitting.Part index state}
    let ctx := fun index : Fin splitting.numCases =>
      (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
    ∀ b : ℝ,
      (∀ D : N.incidence.SplittingData d,
        let outputD := p1218_actual_output_splittingData N wf A true D
        let inherited := q1217_inherited_link_splittingData outputD F.links
        let actual := q1217_actual_tally_splittingData inherited T
        b ≤ (T.steps.countP (fun sa => decide
          (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ)) →
      ∀ index : Fin splitting.numCases,
        q1217SparseWitnessCount
          ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) < k →
        ∀ point ∈ cell index,
          b ≤ ((q1217ActualRefinementChargedPositions gain (ctx index)
            ⟨q1217TallyComponents T, cell index⟩).card : ℝ) := by
  intro N wf F _wfF sourceD nativeD freeD gain originalBase R splitting cell ctx b density index unfilled point
    pointMember
  have full : N.IsFull := (word.trace leaf.1).target_isFull input.full
  have regular : N.incidence.IsRegular := N.incidence.isRegular_of_isFull full
  have regularF := generalCutOutputData_isRegular N wf A regular true
  have epsilonRead : freeD.eps = epsilon := by
    change originalD.eps = epsilon
    exact originalEpsilon
  have nativeLinks : ∀ e f : N.incidence.Edge, nativeD.initialLink e f →
      ∃ first second : N.incidence.BottomEnd, first.val = e ∧ second.val = f ∧
        Sym2.mk first second ∈ N.links.linkPairFinset := by
    rintro e f ⟨first, second, firstAt, secondAt, linked⟩
    refine ⟨first, second, firstAt, secondAt, ?_⟩
    apply (q1218_actual_prefix_splittingData_originalLinks (word.trace leaf.1) sourceD
      (sourceData_link_iff source.molecule.data originalD) first second).mp
    exact ⟨first, second, rfl, rfl, linked⟩
  have nativeLayers : ∀ atom : N.incidence.Atom,
      nativeD.layer atom = (N.layers.atomLayer atom).val := by
    intro atom
    change (source.molecule.data.layers.atomLayer
      ((word.trace leaf.1).retainedAtomEmbedding atom)).val = (N.layers.atomLayer atom).val
    obtain ⟨bounds, read⟩ := (word.trace leaf.1).atomLayer_retainedAtomEmbedding
    simpa only [AtomLayer.val_cast] using (congrArg Subtype.val (read atom)).symm
  have freeLinks : ∀ p q : F.incidence.Port,
      freeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
        LinksEdges F.links (F.incidence.portEdge p) (F.incidence.portEdge q) := by
    intro p q linked
    exact q1217_actual_output_linksEdges N wf A true nativeD nativeLinks _ _ linked
  have freeLayers : ∀ atom : F.incidence.Atom,
      freeD.layer atom = (F.layers.atomLayer atom).val :=
    q1217_actual_output_layer_reader N wf A true nativeD nativeLayers
  obtain ⟨original, inBase, pointRead⟩ := pointMember.1
  obtain ⟨originalState, _inOriginalSupport, rfl⟩ := inBase
  let originalAll := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    input.full originalState
  let testedD := q1218_actual_prefix_splittingData (word.trace leaf.1)
    (q1217PhysicalStateData sourceD originalAll)
  have evaluated : p1218_actual_output_splittingData N wf A true testedD =
      q1217PhysicalStateData freeD point := by
    have read := q1217_actual_prefix_output_physical_state_data
      (word.trace leaf.1) A true sourceD originalAll
    change q1217ActualOutputState N wf A true d
      ((word.trace leaf.1).stateTransport originalAll) = point at pointRead
    change p1218_actual_output_splittingData N wf A true testedD =
      q1217PhysicalStateData freeD
        (q1217ActualOutputState N wf A true d
          ((word.trace leaf.1).stateTransport originalAll)) at read
    rw [pointRead] at read
    exact read
  have densityAt := density testedD
  rw [evaluated] at densityAt
  dsimp only at densityAt
  rw [inherited_physical_state_data] at densityAt
  have charged := q1217_actual_sparse_inherited_corrected_initial_charge_count
    _wfF.linePathWellFormed _wfF.parentAcyclic regularF gain freeD T (ctx index)
    epsilonRead.symm freeLinks freeLayers shapes k index unfilled point pointMember
    (fun _ member => member.2)
  rw [inherited_physical_state_data] at charged
  exact densityAt.trans (by exact_mod_cast charged)

/-- The original rho/C12 sparse entry projects the SAME threshold-parameterized
physical readback once. Its original typed head is unchanged. -/
theorem actual_half_none_initial_charge_density
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (constants : CombinationConstants)
    (T : (generalCutOutputData (word.target leaf.1)
      (word.trace leaf.1).target_wellFormed A true).incidence.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps,
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsTwo sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThree sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsFour sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let N := word.target leaf.1
    let wf : N.WellFormed := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let _wfF : F.WellFormed := generalCutOutputData_wellFormed N wf A true
    let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) sourceD
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let R : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N wf A true d ∘ (word.trace leaf.1).stateTransport) '' originalBase
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let splitting := q1217ActualSparseWitnessSplitting freeD T k
    let cell := fun index : Fin splitting.numCases =>
      R ∩ {state | splitting.Part index state}
    let ctx := fun index : Fin splitting.numCases =>
      (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
    ∀ b : ℝ,
      (∀ D : N.incidence.SplittingData d,
        let outputD := p1218_actual_output_splittingData N wf A true D
        let inherited := q1217_inherited_link_splittingData outputD F.links
        let actual := q1217_actual_tally_splittingData inherited T
        b ≤ (T.steps.countP (fun sa => decide
          (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ)) →
      ∀ index : Fin splitting.numCases,
        q1217SparseWitnessCount
          ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) < k →
        ∀ point ∈ cell index,
          b ≤ ((q1217ActualRefinementChargedPositions gain (ctx index)
            ⟨q1217TallyComponents T, cell index⟩).card : ℝ) := by
  intro N wf F _wfF sourceD nativeD freeD gain originalBase R k splitting cell ctx
  exact actual_half_none_initial_charge_density_at_sparse_threshold input word leaf
    originalD originalEpsilon A (q97PrimitivePortWitnessRhoThreshold source constants) T shapes

end
end Boltzmann.HardSphere.Proposition97Qualified
