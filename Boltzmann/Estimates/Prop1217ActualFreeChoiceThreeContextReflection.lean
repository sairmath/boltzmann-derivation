module

public import Boltzmann.Estimates.Prop1217ActualFreeLinksEdgesReflection
public import Boltzmann.Estimates.Prop1217ActualFreeEarlierLivePortReflection
public import Boltzmann.Estimates.Prop1217ActualTallyComponents
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Choice3 contextual credit on the same literal original Run

The actual free tally reads the supplied original physical point. Decode
each good component and its real fixed, free and earlier live ports through
the same atom and port equivalences. The original component list is exactly
the literal free-tally replay list; its good count is read at the same
indices. No original Tally, Reduction 1, replacement physical reader or
automatic pair goodness is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Every actual Choice3 contextual good witness retains its credit in
the same literal original step list, and that list's good count does not
decrease. The exceptional exclusions are the actual native tally counts. -/
theorem q1217_actual_free_choice_three_context_reflection
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    let nativePoint : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let sourcePoint : Definition94Variables d data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    let nativeCtx : GoodnessContext d F.incidence := ⟨nativeD.eps, {nativePoint}, F.links, F.layers⟩
    let sourceCtx : GoodnessContext d data.incidence := ⟨D.eps, {sourcePoint}, data.links, data.layers⟩
    ∀ T : F.incidence.proposition1217Tally,
      T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
      let sourcePieces := T.steps.map (fun sa => (CutComponent.remainderOf data.incidence
        (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode))
      (∀ (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom),
        T.steps[i]? = some sa →
        nativeCtx.IsGood ((q1217TallyComponents T).take i)
          ((CutComponent.remainderOf F.incidence sa.1).piece sa.2) →
        sourceCtx.IsGood (sourcePieces.take i)
          ((CutComponent.remainderOf data.incidence
            (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode))) ∧
      nativeCtx.goodCount (q1217TallyComponents T) ≤ sourceCtx.goodCount sourcePieces := by
  classical
  intro F atoms decode nativeD nativePoint sourcePoint nativeCtx sourceCtx T noB no44 sourcePieces
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let port := fun p : F.incidence.Port => (ports p).val
  let sourceState := fun V : Finset F.incidence.Atom => Finset.univ \ (A \ V.image decode)
  let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf F.incidence sa.1).piece sa.2
  let sourcePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf M (sourceState sa.1)).piece (sa.2.image decode)
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  obtain ⟨kinds, owners, _, _, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have state (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ A \ V.image decode)) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have sourceMember (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (member : F.incidence.portAtom p ∈ (nativePiece sa).atoms) :
      M.portAtom (port p) ∈ (sourcePiece sa).atoms := by
    change M.portAtom (ports p).val ∈ sa.2.image decode
    rw [owners]
    exact Finset.mem_image.mpr ⟨F.incidence.portAtom p, member, rfl⟩
  have form (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (member : F.incidence.portAtom p ∈ (nativePiece sa).atoms) :
      (nativePiece sa).portForm p = (sourcePiece sa).portForm (port p) :=
    q1217_actual_free_component_portForm_to_source data wf regular A sa.1 sa.2 p member
  have sourceFixed (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (fixed : (nativePiece sa).IsFixedPort p) :
      (sourcePiece sa).IsFixedPort (port p) :=
    ⟨sourceMember sa p fixed.1, (form sa p fixed.1).symm.trans fixed.2⟩
  have sourceFree (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (free : (nativePiece sa).IsFreePort p) :
      (sourcePiece sa).IsFreePort (port p) :=
    ⟨sourceMember sa p free.1, (form sa p free.1).symm.trans free.2⟩
  have sourceEnd (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (ending : (nativePiece sa).IsEndPort p) :
      (sourcePiece sa).IsEndPort (port p) := by
    obtain ⟨status, endingForm⟩ := ending.2
    exact ⟨sourceMember sa p ending.1, status, (form sa p ending.1).symm.trans endingForm⟩
  have sourceOwner (p : F.incidence.Port) (n : F.incidence.Atom)
      (owner : F.incidence.portAtom p = n) : M.portAtom (port p) = decode n :=
    (owners p).trans (congrArg decode owner)
  have sourceNonserial (n : F.incidence.Atom) (p q : F.incidence.Port)
      (nonserial : F.incidence.atomKind n = .O → ¬ F.incidence.SerialPortsAt p q) :
      M.atomKind (decode n) = .O → ¬ M.SerialPortsAt (port p) (port q) := by
    intro kind linked
    exact nonserial ((kinds n).trans kind) ((serial p q).mpr linked)
  have sourceEndPair (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (n : F.incidence.Atom) (p q : F.incidence.Port)
      (ending : (nativePiece sa).EndPairAt n p q) :
      (sourcePiece sa).EndPairAt (decode n) (port p) (port q) := by
    obtain ⟨ownerP, ownerQ, different, endP, endQ, nonserial⟩ := ending
    exact ⟨sourceOwner p n ownerP, sourceOwner q n ownerQ,
      fun same => different (ports.injective (Subtype.ext same)),
      sourceEnd sa p endP, sourceEnd sa q endQ, sourceNonserial n p q nonserial⟩
  have degree (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (n : F.incidence.Atom) (member : n ∈ sa.2) :
      (sourcePiece sa).degree (decode n) = (nativePiece sa).degree n := by
    rw [CutComponent.piece_remainderOf_degree M wf.linePathWellFormed wf.parentAcyclic
        regular (sourceState sa.1) (sa.2.image decode) (Finset.mem_image.mpr ⟨n, member, rfl⟩),
      CutComponent.piece_remainderOf_degree F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic regF sa.1 sa.2 member,
      M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular (Finset.mem_image.mpr ⟨n, member, rfl⟩),
      F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member]
    have read := p1218_actual_free_output_degree_sdiff data wf A (A \ sa.1.image decode)
      Finset.sdiff_subset n
    rw [state sa.1] at read
    exact read.symm
  have singleton (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (n : F.incidence.Atom) (carrier : (nativePiece sa).atoms = {n}) :
      (sourcePiece sa).atoms = {decode n} := by
    change sa.2 = {n} at carrier
    change sa.2.image decode = {decode n}
    rw [carrier, Finset.image_singleton]
  have threeShape (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (shape : (nativePiece sa).IsThree) : (sourcePiece sa).IsThree := by
    obtain ⟨n, carrier, deg⟩ := shape
    have member : n ∈ sa.2 := by change sa.2 = {n} at carrier; rw [carrier]; simp
    exact ⟨decode n, singleton sa n carrier, (degree sa n member).trans deg⟩
  have fourShape (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (shape : (nativePiece sa).IsFour) : (sourcePiece sa).IsFour := by
    obtain ⟨n, carrier, deg⟩ := shape
    have member : n ∈ sa.2 := by change sa.2 = {n} at carrier; rw [carrier]; simp
    exact ⟨decode n, singleton sa n carrier, (degree sa n member).trans deg⟩
  have pairAShape (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ T.steps) (shape : (nativePiece sa).IsThirtyThreeA) :
      (sourcePiece sa).IsThirtyThreeA := by
    have raw := (CutComponent.piece_remainderOf_isThirtyThreeA_iff F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regF sa.1 sa.2).mp shape
    have read := p1218_actual_free_thirtyThreeA data wf regular A (A \ sa.1.image decode)
      Finset.sdiff_subset sa.2
    rw [state sa.1] at read
    exact (CutComponent.piece_remainderOf_isThirtyThreeA_iff M wf.linePathWellFormed
      wf.parentAcyclic regular (sourceState sa.1) (sa.2.image decode)).mpr
        (read (T.piece_subset sa member) raw)
  have phase (p : F.incidence.Port) :
      (nativeD.x (F.incidence.portEdge p), nativeD.v (F.incidence.portEdge p)) =
        (D.x (M.portEdge (port p)), D.v (M.portEdge (port p))) :=
    (p1218_actual_output_splittingData_phase data wf A true D (F.incidence.portEdge p)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun e => (D.x e, D.v e)) p)
  have positions (p : F.incidence.Port) :
      nativeD.x (F.incidence.portEdge p) = D.x (M.portEdge (port p)) := congrArg Prod.fst (phase p)
  have velocities (p : F.incidence.Port) :
      nativeD.v (F.incidence.portEdge p) = D.v (M.portEdge (port p)) := congrArg Prod.snd (phase p)
  have positionsNear (p q : F.incidence.Port)
      (near : nativeCtx.PositionsNear (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.PositionsNear (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have same : z = sourcePoint := Set.mem_singleton_iff.mp member
    subst z
    have read := near nativePoint (Set.mem_singleton _)
    change dist (nativeD.x (F.incidence.portEdge p)) (nativeD.x (F.incidence.portEdge q)) ≤
      nearThreshold d D.eps at read
    change dist (D.x (M.portEdge (port p))) (D.x (M.portEdge (port q))) ≤ nearThreshold d D.eps
    rwa [positions p, positions q] at read
  have positionsFar (p q : F.incidence.Port)
      (far : nativeCtx.PositionsFar (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.PositionsFar (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have same : z = sourcePoint := Set.mem_singleton_iff.mp member
    subst z
    have read := far nativePoint (Set.mem_singleton _)
    change nearThreshold d D.eps ≤
      dist (nativeD.x (F.incidence.portEdge p)) (nativeD.x (F.incidence.portEdge q)) at read
    change nearThreshold d D.eps ≤ dist (D.x (M.portEdge (port p))) (D.x (M.portEdge (port q)))
    rwa [positions p, positions q] at read
  have velocitiesNear (p q : F.incidence.Port)
      (near : nativeCtx.VelocitiesNear (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.VelocitiesNear (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have same : z = sourcePoint := Set.mem_singleton_iff.mp member
    subst z
    have read := near nativePoint (Set.mem_singleton _)
    change dist (nativeD.v (F.incidence.portEdge p)) (nativeD.v (F.incidence.portEdge q)) ≤
      farThreshold d D.eps at read
    change dist (D.v (M.portEdge (port p))) (D.v (M.portEdge (port q))) ≤ farThreshold d D.eps
    rwa [velocities p, velocities q] at read
  have velocitiesFar (p q : F.incidence.Port)
      (far : nativeCtx.VelocitiesFarStrong (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.VelocitiesFarStrong (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have same : z = sourcePoint := Set.mem_singleton_iff.mp member
    subst z
    have read := far nativePoint (Set.mem_singleton _)
    change nearThreshold d D.eps ≤
      dist (nativeD.v (F.incidence.portEdge p)) (nativeD.v (F.incidence.portEdge q)) at read
    change nearThreshold d D.eps ≤ dist (D.v (M.portEdge (port p))) (D.v (M.portEdge (port q)))
    rwa [velocities p, velocities q] at read
  have timesNear (n n' : F.incidence.Atom) (near : nativeCtx.TimesNear n n') :
      sourceCtx.TimesNear (decode n) (decode n') := by
    intro z member
    have same : z = sourcePoint := Set.mem_singleton_iff.mp member
    subst z
    exact near nativePoint (Set.mem_singleton _)
  have timesFar (n n' : F.incidence.Atom) (far : nativeCtx.TimesFar n n') :
      sourceCtx.TimesFar (decode n) (decode n') := by
    intro z member
    have same : z = sourcePoint := Set.mem_singleton_iff.mp member
    subst z
    exact far nativePoint (Set.mem_singleton _)
  have sourceLinks (p q : F.incidence.Port)
      (linked : LinksEdges nativeCtx.links (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      LinksEdges sourceCtx.links (M.portEdge (port p)) (M.portEdge (port q)) :=
    q1217_actual_free_linksEdges_to_source data wf A p q linked
  have earlier (i : ℕ) (n : F.incidence.Atom) (p : F.incidence.Port)
      (prior : GoodnessContext.EarlierLivePort ((q1217TallyComponents T).take i) n p) :
      GoodnessContext.EarlierLivePort (sourcePieces.take i) (decode n) (port p) :=
    q1217_actual_free_earlierLivePort_to_source data wf regular A T.steps i n p prior
  have goodThree (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (good : nativeCtx.IsGoodThree ((q1217TallyComponents T).take i) (nativePiece sa)) :
      sourceCtx.IsGoodThree (sourcePieces.take i) (sourcePiece sa) := by
    obtain ⟨shape, n, carrier, fixed, fixedPort, fixedOwner, witness⟩ := good
    refine ⟨threeShape sa shape, decode n, singleton sa n carrier, port fixed,
      sourceFixed sa fixed fixedPort, sourceOwner fixed n fixedOwner, ?_⟩
    rcases witness with ⟨old, priorPort, prior, close⟩ | ⟨p, q, pair, close⟩
    · refine Or.inl ⟨decode old, port priorPort, earlier i old priorPort prior, ?_⟩
      rcases close with time | ⟨p, free, owner, nonserial, close⟩
      · exact Or.inl (timesNear n old time)
      · refine Or.inr ⟨port p, sourceFree sa p free, sourceOwner p n owner,
          sourceNonserial n p fixed nonserial, ?_⟩
        rcases close with near | linked
        · exact Or.inl (positionsNear p priorPort near)
        · exact Or.inr (sourceLinks p priorPort linked)
    · refine Or.inr ⟨port p, port q, sourceEndPair sa n p q pair, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (velocitiesNear p q velocity)
      · exact Or.inr (Or.inl (positionsNear p q position))
      · exact Or.inr (Or.inr (sourceLinks p q linked))
  have goodPairA (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ T.steps) (good : nativeCtx.IsGoodThirtyThreeA (nativePiece sa)) :
      sourceCtx.IsGoodThirtyThreeA (sourcePiece sa) := by
    obtain ⟨shape, n, n', different, carrier, p, q, fixedP, ownerP, fixedQ, ownerQ, far⟩ := good
    refine ⟨pairAShape sa member shape, decode n, decode n',
      fun same => different (injective same), ?_, port p, port q,
      sourceFixed sa p fixedP, sourceOwner p n ownerP,
      sourceFixed sa q fixedQ, sourceOwner q n' ownerQ, ?_⟩
    · change sa.2 = {n, n'} at carrier
      change sa.2.image decode = {decode n, decode n'}
      rw [carrier, Finset.image_insert, Finset.image_singleton]
    · rcases far with position | velocity | time | layer
      · exact Or.inl (positionsFar p q position)
      · exact Or.inr (Or.inl (velocitiesFar p q velocity))
      · exact Or.inr (Or.inr (Or.inl (timesFar n n' time)))
      · have layers (a : F.incidence.Atom) :
            F.layers.atomLayer a = data.layers.atomLayer (decode a) := rfl
        exact Or.inr (Or.inr (Or.inr (by
          change data.layers.atomLayer (decode n) ≠ data.layers.atomLayer (decode n')
          rwa [layers n, layers n'] at layer)))
  have goodFour (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (good : nativeCtx.IsGoodFour ((q1217TallyComponents T).take i) (nativePiece sa)) :
      sourceCtx.IsGoodFour (sourcePieces.take i) (sourcePiece sa) := by
    obtain ⟨shape, n, carrier, witness⟩ := good
    refine ⟨fourShape sa shape, decode n, singleton sa n carrier, ?_⟩
    rcases witness with ⟨old, priorPort, prior, p, free, owner, close⟩ | ⟨p, q, pair, close⟩
    · refine Or.inl ⟨decode old, port priorPort, earlier i old priorPort prior,
        port p, sourceFree sa p free, sourceOwner p n owner, ?_⟩
      rcases close with near | linked
      · exact Or.inl (positionsNear p priorPort near)
      · exact Or.inr (sourceLinks p priorPort linked)
    · refine Or.inr ⟨port p, port q, sourceEndPair sa n p q pair, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (velocitiesNear p q velocity)
      · exact Or.inr (Or.inl (positionsNear p q position))
      · exact Or.inr (Or.inr (sourceLinks p q linked))
  have transport (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (atIndex : T.steps[i]? = some sa)
      (good : nativeCtx.IsGood ((q1217TallyComponents T).take i) (nativePiece sa)) :
      sourceCtx.IsGood (sourcePieces.take i) (sourcePiece sa) := by
    have member : sa ∈ T.steps := List.mem_of_getElem? atIndex
    rcases good with three | pairA | pairB | fortyFour | four
    · exact Or.inl (goodThree i sa three)
    · exact Or.inr (Or.inl (goodPairA sa member pairA))
    · have raw := (CutComponent.piece_remainderOf_isThirtyThreeB_iff F.incidence
        wfF.linePathWellFormed wfF.parentAcyclic regF sa.1 sa.2).mp pairB.1
      exact ((List.countP_eq_zero.mp noB sa member) (decide_eq_true raw)).elim
    · have raw := (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
        wfF.linePathWellFormed wfF.parentAcyclic regF sa.1 sa.2).mp fortyFour.1
      exact ((List.countP_eq_zero.mp no44 sa member) (decide_eq_true raw)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (goodFour i sa four))))
  refine ⟨transport, ?_⟩
  have lengthEq : (q1217TallyComponents T).length = sourcePieces.length := by
    change (T.steps.map nativePiece).length = (T.steps.map sourcePiece).length
    simp only [List.length_map]
  unfold GoodnessContext.goodCount
  rw [lengthEq]
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i _ counted
  simp only [decide_eq_true_eq] at counted ⊢
  obtain ⟨X, atIndex, good⟩ := counted
  rw [q1217TallyComponents, List.getElem?_map] at atIndex
  obtain ⟨sa, nativeIndex, rfl⟩ := Option.map_eq_some_iff.mp atIndex
  refine ⟨sourcePiece sa, ?_, transport i sa nativeIndex good⟩
  change (T.steps.map sourcePiece)[i]? = some (sourcePiece sa)
  simp only [List.getElem?_map, nativeIndex, Option.map_some]

end Boltzmann.HardSphere
