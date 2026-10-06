module

public import Boltzmann.Estimates.Prop97ActualFreeGainReflection
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability
public import Boltzmann.Estimates.Prop1217ActualFreeEarlierLivePortReflection
public import Boltzmann.Estimates.Prop1217ActualFreeLinksEdgesReflection
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification
public import Boltzmann.Molecule.Cutting.Definition94Toy
public import Boltzmann.Molecule.Definition73ODeletionRetainedRegularity
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport

/-!
# Old good Three, 33A and Four witnesses on the same qualified leaf

The original qualified leaf supplies regular contact on its exact full-chart
image after the actual deletion prefix. The published general-cut reader
therefore reads each retained port's original phase for arbitrary A.
Transport the old-good alternatives needed by the allowed native
pieces. The source components and earlier list are the literal images of
the same (V,B) list, without a replacement tally or history certificate.

Marked Three/Four correction remains the existing actual gain reflection.
No normal-piece reflection, 33B/44 transport or whole-word count is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open RawIncidence.Definition73AtomBranchPresentation
open OvSegment.GeneralCutPhaseReader OvSegment.GeneralCutRegularContactSupport
open ActualProfileCutTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem prefix_regular_contact {d : ℕ} :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (∀ atom, state ∈
        (sourcePresentations atom).definition73RegularContactStateSet epsilon) →
      ∀ atom, trace.stateTransport state ∈
        (targetPresentations atom).definition73RegularContactStateSet epsilon
  | _, _, .done data pathWf, sourcePresentations, targetPresentations, epsilon, state, contact => by
      intro atom
      rw [← definition73RegularContactStateSet_eq_of_presentation pathWf.linePathWellFormed
        (sourcePresentations atom) (targetPresentations atom) epsilon]
      exact contact atom
  | _, _, .step first rest, sourcePresentations, targetPresentations, epsilon, state, contact => by
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have next := first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
        sourcePresentations middlePresentations epsilon state contact
      exact prefix_regular_contact rest middlePresentations targetPresentations epsilon
        (first.definition73RealAssociatedStateTransport state) next

private theorem actual_free_port_phase_of_contact
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition94Variables d data.incidence)
    (contact : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (p : (generalCutOutputData data wf A true).incidence.Port) :
    (q1217ActualOutputState data wf A true d state).1
        ((generalCutOutputData data wf A true).incidence.portEdge p) =
      state.1 (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true p).val) := by
  let r := generalCutOutputRealization data wf A true
  have mapped := congrArg (fun edge => (r.edgeEquiv.symm edge).val)
    (r.portEdge_map (r.portEquiv.symm p))
  have edgeRead : (generalCutOutputEdgeEquiv data wf A true
      ((generalCutOutputData data wf A true).incidence.portEdge p)).val =
      (generalCutData data wf A).incidence.portEdge
        (generalCutOutputPortEquiv data wf A true p).val := by
    change (r.edgeEquiv.symm
      ((generalCutOutputData data wf A true).incidence.portEdge p)).val = _
    calc
      _ = (r.portEquiv.symm p).edge.val := by
        simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using mapped
      _ = _ := rfl
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d state.1 _ = _
  rw [edgeRead]
  exact congrFun (generalCutPhaseReader_port_function_of_regularContact
    wf.linePathWellFormed A d wf.parentAcyclic presentations epsilon state contact)
      (generalCutOutputPortEquiv data wf A true p).val

private theorem old_good_three_and_pair_from_contact
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) {d : ℕ} (epsilon : ℝ)
    (support : Set (Definition94Variables d data.incidence))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ state ∈ support, ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let reader := q1217ActualOutputState data wf A true d
    let nativeCtx : GoodnessContext d F.incidence :=
      ⟨epsilon, reader '' support, F.links, F.layers⟩
    let sourceCtx : GoodnessContext d data.incidence :=
      ⟨epsilon, support, data.links, data.layers⟩
    ∀ (steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom))
      (i : ℕ) (V B : Finset F.incidence.Atom), B ⊆ V →
      let Y := (CutComponent.remainderOf F.incidence V).piece B
      let X := (CutComponent.remainderOf data.incidence
        (Finset.univ \ (A \ V.image decode))).piece (B.image decode)
      let nativeEarlier := (steps.map (fun sa =>
        (CutComponent.remainderOf F.incidence sa.1).piece sa.2)).take i
      let sourceEarlier := (steps.map (fun sa =>
        (CutComponent.remainderOf data.incidence
          (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode))).take i
      (nativeCtx.IsGoodThree nativeEarlier Y → sourceCtx.IsGoodThree sourceEarlier X) ∧
      (nativeCtx.IsGoodThirtyThreeA Y → sourceCtx.IsGoodThirtyThreeA X) ∧
      (nativeCtx.IsGoodFour nativeEarlier Y → sourceCtx.IsGoodFour sourceEarlier X) := by
  intro F atoms decode reader nativeCtx sourceCtx steps i V B inside Y X nativeEarlier sourceEarlier
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let port := fun p : F.incidence.Port => (ports p).val
  let E := A \ V.image decode
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  obtain ⟨kinds, owners, _, _, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have state : (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ E)) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have sourceMember (p : F.incidence.Port) (member : F.incidence.portAtom p ∈ Y.atoms) :
      M.portAtom (port p) ∈ X.atoms := by
    change M.portAtom (ports p).val ∈ B.image decode
    rw [owners]
    exact Finset.mem_image_of_mem decode member
  have form (p : F.incidence.Port) (member : F.incidence.portAtom p ∈ Y.atoms) :
      Y.portForm p = X.portForm (port p) :=
    q1217_actual_free_component_portForm_to_source data wf regular A V B p member
  have sourceFixed (p : F.incidence.Port) (fixed : Y.IsFixedPort p) :
      X.IsFixedPort (port p) :=
    ⟨sourceMember p fixed.1, (form p fixed.1).symm.trans fixed.2⟩
  have sourceFree (p : F.incidence.Port) (free : Y.IsFreePort p) :
      X.IsFreePort (port p) :=
    ⟨sourceMember p free.1, (form p free.1).symm.trans free.2⟩
  have sourceEnd (p : F.incidence.Port) (ending : Y.IsEndPort p) :
      X.IsEndPort (port p) := by
    obtain ⟨status, endingForm⟩ := ending.2
    exact ⟨sourceMember p ending.1, status, (form p ending.1).symm.trans endingForm⟩
  have sourceOwner (p : F.incidence.Port) (n : F.incidence.Atom)
      (owner : F.incidence.portAtom p = n) : M.portAtom (port p) = decode n :=
    (owners p).trans (congrArg decode owner)
  have sourceNonserial (n : F.incidence.Atom) (p q : F.incidence.Port)
      (nonserial : F.incidence.atomKind n = .O → ¬ F.incidence.SerialPortsAt p q) :
      M.atomKind (decode n) = .O → ¬ M.SerialPortsAt (port p) (port q) := by
    intro kind linked
    exact nonserial ((kinds n).trans kind) ((serial p q).mpr linked)
  have sourceEndPair (n : F.incidence.Atom) (p q : F.incidence.Port)
      (ending : Y.EndPairAt n p q) : X.EndPairAt (decode n) (port p) (port q) := by
    obtain ⟨ownerP, ownerQ, different, endP, endQ, nonserial⟩ := ending
    exact ⟨sourceOwner p n ownerP, sourceOwner q n ownerQ,
      fun same => different (ports.injective (Subtype.ext same)),
      sourceEnd p endP, sourceEnd q endQ, sourceNonserial n p q nonserial⟩
  have degree (n : F.incidence.Atom) (member : n ∈ B) : X.degree (decode n) = Y.degree n := by
    rw [CutComponent.piece_remainderOf_degree M wf.linePathWellFormed wf.parentAcyclic
        regular (Finset.univ \ E) (B.image decode) (Finset.mem_image_of_mem decode member),
      CutComponent.piece_remainderOf_degree F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic regF V B member,
      M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular (Finset.mem_image_of_mem decode member),
      F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member]
    have read := p1218_actual_free_output_degree_sdiff data wf A E Finset.sdiff_subset n
    rw [state] at read
    exact read.symm
  have singleton (n : F.incidence.Atom) (carrier : Y.atoms = {n}) : X.atoms = {decode n} := by
    change B = {n} at carrier
    change B.image decode = {decode n}
    rw [carrier, Finset.image_singleton]
  have threeShape (shape : Y.IsThree) : X.IsThree := by
    obtain ⟨n, carrier, deg⟩ := shape
    have member : n ∈ B := by change B = {n} at carrier; rw [carrier]; simp
    exact ⟨decode n, singleton n carrier, (degree n member).trans deg⟩
  have fourShape (shape : Y.IsFour) : X.IsFour := by
    obtain ⟨n, carrier, deg⟩ := shape
    have member : n ∈ B := by change B = {n} at carrier; rw [carrier]; simp
    exact ⟨decode n, singleton n carrier, (degree n member).trans deg⟩
  have pairAShape (shape : Y.IsThirtyThreeA) : X.IsThirtyThreeA := by
    have raw := (CutComponent.piece_remainderOf_isThirtyThreeA_iff F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regF V B).mp shape
    have read := p1218_actual_free_thirtyThreeA data wf regular A E Finset.sdiff_subset B
    rw [state] at read
    exact (CutComponent.piece_remainderOf_isThirtyThreeA_iff M wf.linePathWellFormed
      wf.parentAcyclic regular (Finset.univ \ E) (B.image decode)).mpr (read inside raw)
  have phase (z : Definition94Variables d M) (member : z ∈ support) (p : F.incidence.Port) :
      (reader z).1 (F.incidence.portEdge p) = z.1 (M.portEdge (port p)) :=
    actual_free_port_phase_of_contact data wf A epsilon presentations z (contact z member) p
  have positionsNear (p q : F.incidence.Port)
      (near : nativeCtx.PositionsNear (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.PositionsNear (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have read := near (reader z) (Set.mem_image_of_mem reader member)
    change dist ((reader z).1 _).1 ((reader z).1 _).1 ≤ nearThreshold d epsilon at read
    change dist (z.1 (M.portEdge (port p))).1 (z.1 (M.portEdge (port q))).1 ≤ nearThreshold d epsilon
    rwa [phase z member p, phase z member q] at read
  have positionsFar (p q : F.incidence.Port)
      (far : nativeCtx.PositionsFar (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.PositionsFar (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have read := far (reader z) (Set.mem_image_of_mem reader member)
    change nearThreshold d epsilon ≤ dist ((reader z).1 _).1 ((reader z).1 _).1 at read
    change nearThreshold d epsilon ≤ dist (z.1 (M.portEdge (port p))).1 (z.1 (M.portEdge (port q))).1
    rwa [phase z member p, phase z member q] at read
  have velocitiesNear (p q : F.incidence.Port)
      (near : nativeCtx.VelocitiesNear (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.VelocitiesNear (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have read := near (reader z) (Set.mem_image_of_mem reader member)
    change dist ((reader z).1 _).2 ((reader z).1 _).2 ≤ farThreshold d epsilon at read
    change dist (z.1 (M.portEdge (port p))).2 (z.1 (M.portEdge (port q))).2 ≤ farThreshold d epsilon
    rwa [phase z member p, phase z member q] at read
  have velocitiesFar (p q : F.incidence.Port)
      (far : nativeCtx.VelocitiesFarStrong (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.VelocitiesFarStrong (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have read := far (reader z) (Set.mem_image_of_mem reader member)
    change nearThreshold d epsilon ≤ dist ((reader z).1 _).2 ((reader z).1 _).2 at read
    change nearThreshold d epsilon ≤ dist (z.1 (M.portEdge (port p))).2 (z.1 (M.portEdge (port q))).2
    rwa [phase z member p, phase z member q] at read
  have timesNear (n n' : F.incidence.Atom) (near : nativeCtx.TimesNear n n') :
      sourceCtx.TimesNear (decode n) (decode n') := by
    intro z member
    have read := near (reader z) (Set.mem_image_of_mem reader member)
    change |z.2 (decode n) - z.2 (decode n')| ≤ farThreshold d epsilon at read
    exact read
  have timesFar (n n' : F.incidence.Atom) (far : nativeCtx.TimesFar n n') :
      sourceCtx.TimesFar (decode n) (decode n') := by
    intro z member
    have read := far (reader z) (Set.mem_image_of_mem reader member)
    change farThreshold d epsilon ≤ |z.2 (decode n) - z.2 (decode n')| at read
    exact read
  have sourceLinks (p q : F.incidence.Port)
      (linked : LinksEdges nativeCtx.links (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      LinksEdges sourceCtx.links (M.portEdge (port p)) (M.portEdge (port q)) :=
    q1217_actual_free_linksEdges_to_source data wf A p q linked
  have earlier (n : F.incidence.Atom) (p : F.incidence.Port)
      (prior : GoodnessContext.EarlierLivePort nativeEarlier n p) :
      GoodnessContext.EarlierLivePort sourceEarlier (decode n) (port p) :=
    q1217_actual_free_earlierLivePort_to_source data wf regular A steps i n p prior
  refine ⟨?_, ?_, ?_⟩
  · intro good
    obtain ⟨shape, n, carrier, fixed, fixedPort, fixedOwner, witness⟩ := good
    refine ⟨threeShape shape, decode n, singleton n carrier, port fixed,
      sourceFixed fixed fixedPort, sourceOwner fixed n fixedOwner, ?_⟩
    rcases witness with ⟨old, priorPort, prior, close⟩ | ⟨p, q, pair, close⟩
    · refine Or.inl ⟨decode old, port priorPort, earlier old priorPort prior, ?_⟩
      rcases close with time | ⟨p, free, owner, nonserial, close⟩
      · exact Or.inl (timesNear n old time)
      · refine Or.inr ⟨port p, sourceFree p free, sourceOwner p n owner,
          sourceNonserial n p fixed nonserial, ?_⟩
        rcases close with near | linked
        · exact Or.inl (positionsNear p priorPort near)
        · exact Or.inr (sourceLinks p priorPort linked)
    · refine Or.inr ⟨port p, port q, sourceEndPair n p q pair, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (velocitiesNear p q velocity)
      · exact Or.inr (Or.inl (positionsNear p q position))
      · exact Or.inr (Or.inr (sourceLinks p q linked))
  · intro good
    obtain ⟨shape, n, n', different, carrier, p, q, fixedP, ownerP, fixedQ, ownerQ, far⟩ := good
    refine ⟨pairAShape shape, decode n, decode n', fun same => different (injective same),
      ?_, port p, port q, sourceFixed p fixedP, sourceOwner p n ownerP,
      sourceFixed q fixedQ, sourceOwner q n' ownerQ, ?_⟩
    · change B = {n, n'} at carrier
      change B.image decode = {decode n, decode n'}
      rw [carrier, Finset.image_insert, Finset.image_singleton]
    · rcases far with position | velocity | time | layer
      · exact Or.inl (positionsFar p q position)
      · exact Or.inr (Or.inl (velocitiesFar p q velocity))
      · exact Or.inr (Or.inr (Or.inl (timesFar n n' time)))
      · have layers (a : F.incidence.Atom) : F.layers.atomLayer a = data.layers.atomLayer (decode a) := rfl
        exact Or.inr (Or.inr (Or.inr (by
          change data.layers.atomLayer (decode n) ≠ data.layers.atomLayer (decode n')
          rwa [layers n, layers n'] at layer)))
  · intro good
    obtain ⟨shape, n, carrier, witness⟩ := good
    refine ⟨fourShape shape, decode n, singleton n carrier, ?_⟩
    rcases witness with ⟨old, priorPort, prior, p, free, owner, close⟩ | ⟨p, q, pair, close⟩
    · refine Or.inl ⟨decode old, port priorPort, earlier old priorPort prior,
        port p, sourceFree p free, sourceOwner p n owner, ?_⟩
      rcases close with near | linked
      · exact Or.inl (positionsNear p priorPort near)
      · exact Or.inr (sourceLinks p priorPort linked)
    · refine Or.inr ⟨port p, port q, sourceEndPair n p q pair, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (velocitiesNear p q velocity)
      · exact Or.inr (Or.inl (positionsNear p q position))
      · exact Or.inr (Or.inr (sourceLinks p q linked))

namespace Proposition97Qualified

private theorem actual_leaf_regular_contact
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    ∀ state ∈ (goodnessContext input word leaf).restriction, ∀ atom,
      state ∈ (((word.trace leaf.1).target_wellFormed.definition73AtomBranchPresentationFamily)
        atom).definition73RegularContactStateSet epsilon := by
  intro state member atom
  change state ∈ definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    ((word.trace leaf.1).target_isFull input.full) ''
      (stageMap (word.trace leaf.1) input.full '' (input.support ∩ originalCell input word leaf)) at member
  obtain ⟨currentState, ⟨originalState, originalMember, rfl⟩, rfl⟩ := member
  have contact := prefix_regular_contact (word.trace leaf.1) input.presentations
    (word.trace leaf.1).target_wellFormed.definition73AtomBranchPresentationFamily epsilon
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full originalState)
    originalMember.1.2 atom
  simpa only [stageMap, MeasurableEquiv.apply_symm_apply] using contact

/-- A native old-good Three reads at the SAME original qualified leaf,
same current (V,B), and same literal mapped earlier prefix. -/
theorem q97_actual_leaf_free_old_good_three
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let reader := q1217ActualOutputState N wf A true d
    let nativeCtx : GoodnessContext d F.incidence :=
      ⟨epsilon, reader '' (goodnessContext input word leaf).restriction, F.links, F.layers⟩
    ∀ (steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom))
      (i : ℕ) (V B : Finset F.incidence.Atom) (_atStep : steps[i]? = some (V, B))
      (_inside : B ⊆ V),
      nativeCtx.IsGoodThree
        ((steps.map (fun sa => (CutComponent.remainderOf F.incidence sa.1).piece sa.2)).take i)
        ((CutComponent.remainderOf F.incidence V).piece B) →
      (goodnessContext input word leaf).IsGoodThree
        ((steps.map (fun sa => (CutComponent.remainderOf N.incidence
          (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode))).take i)
        ((CutComponent.remainderOf N.incidence
          (Finset.univ \ (A \ V.image decode))).piece (B.image decode)) := by
  intro N wf F decode reader nativeCtx steps i V B _atStep inside good
  have regular := N.incidence.isRegular_of_isFull ((word.trace leaf.1).target_isFull input.full)
  exact (old_good_three_and_pair_from_contact N wf regular A epsilon
    (goodnessContext input word leaf).restriction wf.definition73AtomBranchPresentationFamily
    (actual_leaf_regular_contact input word leaf) steps i V B inside).1 good

/-- A native old-good 33A reads its real fixed ports, clocks, layers and
far alternative on the SAME original qualified leaf support image. -/
theorem q97_actual_leaf_free_old_good_thirtyThreeA
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let reader := q1217ActualOutputState N wf A true d
    let nativeCtx : GoodnessContext d F.incidence :=
      ⟨epsilon, reader '' (goodnessContext input word leaf).restriction, F.links, F.layers⟩
    ∀ (steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom))
      (i : ℕ) (V B : Finset F.incidence.Atom) (_atStep : steps[i]? = some (V, B))
      (_inside : B ⊆ V),
      nativeCtx.IsGoodThirtyThreeA ((CutComponent.remainderOf F.incidence V).piece B) →
      (goodnessContext input word leaf).IsGoodThirtyThreeA
        ((CutComponent.remainderOf N.incidence
          (Finset.univ \ (A \ V.image decode))).piece (B.image decode)) := by
  intro N wf F decode reader nativeCtx steps i V B _atStep inside good
  have regular := N.incidence.isRegular_of_isFull ((word.trace leaf.1).target_isFull input.full)
  exact (old_good_three_and_pair_from_contact N wf regular A epsilon
    (goodnessContext input word leaf).restriction wf.definition73AtomBranchPresentationFamily
    (actual_leaf_regular_contact input word leaf) steps i V B inside).2.1 good

/-- A native old-good Four reads its true free ports, end pair and literal
earlier prefix on the SAME original qualified leaf support image. -/
theorem q97_actual_leaf_free_old_good_four
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let reader := q1217ActualOutputState N wf A true d
    let nativeCtx : GoodnessContext d F.incidence :=
      ⟨epsilon, reader '' (goodnessContext input word leaf).restriction, F.links, F.layers⟩
    ∀ (steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom))
      (i : ℕ) (V B : Finset F.incidence.Atom) (_atStep : steps[i]? = some (V, B))
      (_inside : B ⊆ V),
      nativeCtx.IsGoodFour
        ((steps.map (fun sa => (CutComponent.remainderOf F.incidence sa.1).piece sa.2)).take i)
        ((CutComponent.remainderOf F.incidence V).piece B) →
      (goodnessContext input word leaf).IsGoodFour
        ((steps.map (fun sa => (CutComponent.remainderOf N.incidence
          (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode))).take i)
        ((CutComponent.remainderOf N.incidence
          (Finset.univ \ (A \ V.image decode))).piece (B.image decode)) := by
  intro N wf F decode reader nativeCtx steps i V B _atStep inside good
  have regular := N.incidence.isRegular_of_isFull ((word.trace leaf.1).target_isFull input.full)
  exact (old_good_three_and_pair_from_contact N wf regular A epsilon
    (goodnessContext input word leaf).restriction wf.definition73AtomBranchPresentationFamily
    (actual_leaf_regular_contact input word leaf) steps i V B inside).2.2 good

end Proposition97Qualified
end
end Boltzmann.HardSphere
