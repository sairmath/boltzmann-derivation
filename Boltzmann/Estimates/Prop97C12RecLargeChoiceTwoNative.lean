module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoConnect
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeDegree
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeConnected
public import Boltzmann.Molecule.Section14CSkeletonEmbeddingGeometry
public import Boltzmann.Molecule.Section14TreeParticleCount
public import Boltzmann.Molecule.ActualSkeletonRawRankBound
public import Boltzmann.Molecule.Definition83GeneralCutComponents
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeLaterState

/-!
# Choice 2 on one layer component: the standalone pieces (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
p. 133): "by Proposition 12.2 (4), we can subsequently cut it into elementary
molecules using UP or DOWN".  Proposition 12.2 is applied to the piece
`Q_j ∪ {p_j}` as a molecule of its own, cut as free from the current state.

For the piece of a cluster at the state of its rank, the literal standalone
free output (the existing fixed-then-free materialization) is shown to be:
* ov-connected (`native_connected`);
* free of C-bottom fixed ends (`native_noCBottom`);
* of degree four everywhere for the root, and with exactly one degree-three
  atom (its joining O-atom) otherwise (`native_root_degrees`,
  `native_nonroot_degrees`);
* of recollision number at least the exact cluster recollision number
  (`native_rank`): each layer C-skeleton bond of the cluster is an ov-adjacency
  intact in the state, hence a C-skeleton bond of the free output.

The generic statements are source-local copies of the private helpers of the
published `Section14ClusterNativeBoundary`, `Section14ClusterNativeCEmbedding`,
`Section14ClusterNativeRank` and `Section14ExactClusterSourceEmbedding`; no
private declaration is referenced.

Nonclaims: no run, good, Four or count statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Combinatorics
open Boltzmann.Molecule.MoleculeData.GeneralCutComponents Boltzmann.Molecule.GeneralCutOutputRegular

noncomputable section

namespace C12ChoiceTwo

/-! ## Generic facts on the fixed-then-free output -/

-- Copied from `Section14ClusterNativeBoundary.current_free_no_bottom`.
theorem current_free_no_bottom (data : MoleculeData) (wf : data.WellFormed)
    (S A : Finset data.incidence.Atom)
    (source : data.incidence.NoCBottomFixedEndIn S A) :
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF B true
    G.incidence.NoCBottomFixedEnd := by
  intro F wfF atomsF B G
  let portsF := generalCutOutputPortEquiv data wf Sᶜ false
  let portsG := generalCutOutputPortEquiv F wfF B true
  obtain ⟨kindsF, ownerF, _, sidesF, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  obtain ⟨kindsG, ownerG, _, sidesG, _⟩ := p1218_actual_output_literal_decoders F wfF B true
  intro port kind side fixed
  have selected : F.incidence.portAtom (portsG port).val ∈ B :=
    of_decide_eq_true (portsG port).property
  have originalMember : data.incidence.portAtom (portsF (portsG port).val).val ∈ A := by
    rw [ownerF]
    exact (Finset.mem_filter.mp selected).2
  have originalKind : data.incidence.atomKind (data.incidence.portAtom (portsF (portsG port).val).val) = .C := by
    rw [ownerF, ← kindsF, ownerG, ← kindsG]
    exact kind
  have originalSide : data.incidence.portSide (portsF (portsG port).val).val = .bottom :=
    ((sidesF (portsG port).val).symm.trans (sidesG port).symm).trans side
  have law := p1218_stageFour_second_free_cPort_fixed_sdiff_iff data wf S A ∅
    (Finset.empty_subset _) port (Finset.notMem_empty _) originalKind
  simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at law
  exact source _ originalMember originalKind originalSide
    (law.mp ((G.incidence.portForm_univ port).trans fixed))

-- Copied from `Section14ClusterNativeCEmbedding.current_piece_bond`.
theorem current_piece_bond (N : RawIncidence) (S A : Finset N.Atom)
    (a b : N.Atom) (ha : a ∈ A) (hb : b ∈ A)
    (adjacent : N.proposition1218OvAdjacentIn S a b) :
    ((CutComponent.remainderOf N S).piece A).BondBetween a b := by
  let C := (CutComponent.remainderOf N S).piece A
  have forward {a b : N.Atom} (ha : a ∈ A) (hb : b ∈ A) (parent : N.OvParentIn S a b) :
      C.BondBetween a b := by
    obtain ⟨q, owner, bottom, intact, different, sees⟩ := parent
    obtain ⟨r, ownerR, _, same, seesBack⟩ := N.exists_top_port_of_seesAtom_bottom bottom sees
    have rIntact := (N.segmentIntact_congr S same).mp intact
    have back : N.SeesAtom r a := by rwa [owner] at seesBack
    refine ⟨q, r, owner, ownerR, ?_, ?_, sees, back⟩
    · exact C.portForm_of_continues (fun broken => broken intact)
        ⟨b, hb, by rw [owner]; exact different, sees⟩
    · exact C.portForm_of_continues (fun broken => broken rIntact)
        ⟨a, ha, by rw [ownerR]; exact Ne.symm different, back⟩
  rcases adjacent with parent | parent
  · exact forward ha hb parent
  · obtain ⟨q, r, owner, ownerR, form, formR, sees, back⟩ := forward hb ha parent
    exact ⟨r, q, ownerR, owner, formR, form, back, sees⟩

-- Copied from `Section14ClusterNativeCEmbedding.current_free_c_embedding`.
theorem current_free_c_embedding (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
    let atomsG := generalCutOutputAtomEquiv fixed wfFixed B true
    ∃ vertices : {a : data.incidence.CAtom // a.val ∈ A} ↪ free.incidence.CAtom,
      (∀ a, (atomsF (atomsG (vertices a).val).val).val = a.val.val) ∧
      ∀ a b, data.incidence.proposition1218OvAdjacentIn S a.val.val b.val.val →
        (free.incidence.cSkeletonBondMultigraph wfFree.linePathWellFormed).Adjacent (vertices a) (vertices b) := by
  intro fixed wfFixed atomsF B free wfFree atomsG
  obtain ⟨atoms, _, decoded, kinds, _, _, _, _, _⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular S A inside
  let lift (a : {a : data.incidence.CAtom // a.val ∈ A}) : free.incidence.Atom :=
    atoms.symm ⟨a.val.val, a.property⟩
  have liftOwner (a : {a : data.incidence.CAtom // a.val ∈ A}) :
      (atoms (lift a)).val = a.val.val := congrArg Subtype.val (atoms.apply_symm_apply _)
  have liftKind (a : {a : data.incidence.CAtom // a.val ∈ A}) :
      free.incidence.atomKind (lift a) = .C := by
    exact (kinds (lift a)).trans ((congrArg data.incidence.atomKind (liftOwner a)).trans a.val.property)
  let vertices : {a : data.incidence.CAtom // a.val ∈ A} ↪ free.incidence.CAtom := {
    toFun := fun a => ⟨lift a, liftKind a⟩
    inj' := by
      intro a b equal
      have same : lift a = lift b := congrArg Subtype.val equal
      have original : a.val.val = b.val.val :=
        (liftOwner a).symm.trans ((congrArg (fun x => (atoms x).val) same).trans (liftOwner b))
      exact Subtype.ext (Subtype.ext original) }
  have decode (a : {a : data.incidence.CAtom // a.val ∈ A}) :
      (atomsF (atomsG (vertices a).val).val).val = a.val.val :=
    (decoded _).symm.trans (liftOwner a)
  refine ⟨vertices, decode, ?_⟩
  intro a b adjacent
  have nativeBond : (CutComponent.whole free.incidence).BondBetween (vertices a).val (vertices b).val := by
    apply (p1218_stageFour_second_free_bondBetween_iff data wf regular S A inside _ _).mpr
    rw [decode, decode]
    exact current_piece_bond data.incidence S A a.val.val b.val.val a.property b.property adjacent
  obtain ⟨q, _, owner, _, _, _, sees, _⟩ := nativeBond
  have native : free.incidence.OvAdjacent (vertices a).val (vertices b).val := by
    cases side : free.incidence.portSide q with
    | bottom => exact Or.inl (by
        simpa only [owner] using free.incidence.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (by
        simpa only [owner] using free.incidence.ovParent_of_seesAtom_top side sees)
  exact Section14ClusterPieces.c_skeleton_adjacent_of_ovAdjacent free.incidence wfFree.linePathWellFormed
    wfFree.parentAcyclic (vertices a) (vertices b) native

-- Copied from `Section14ClusterNativeRank.rank_le_from_edges`.
theorem rank_le_from_edges
    {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    (source : FiniteUndirectedMultigraph V E) (target : FiniteUndirectedMultigraph V' E')
    (vertices : V ↪ V') (simple : Function.Injective source.endpoints)
    (realizes : ∀ e, ∃ f, target.endpoints f = Sym2.map vertices (source.endpoints e)) :
    source.circuitRank ≤ target.circuitRank := by
  let edgeMap : E → E' := fun e => Classical.choose (realizes e)
  have law (e : E) : target.endpoints (edgeMap e) = Sym2.map vertices (source.endpoints e) :=
    Classical.choose_spec (realizes e)
  let edges : E ↪ E' := {
    toFun := edgeMap
    inj' := by
      intro a b same
      apply simple
      apply Sym2.map.injective vertices.injective
      exact (law a).symm.trans ((congrArg target.endpoints same).trans (law b)) }
  exact source.section15_circuitRank_le_of_embeddings target vertices edges law

-- Copied from `Section14ExactClusterSourceEmbedding.exact_edge_endpoints`.
theorem exact_edge_endpoints (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (cluster : data.ExactLayerCluster layer)
    (bond : data.ExactLayerClusterBond wf layer cluster) :
    Sym2.map (fun a : data.ExactLayerClusterCAtom wf layer cluster => a.val.val)
      ((data.exactLayerClusterBondMultigraph wf layer cluster).endpoints bond) =
        (data.incidence.cSkeletonBondMultigraph wf.linePathWellFormed).endpoints bond.val.val := by
  change Sym2.map (fun a : data.ExactLayerClusterCAtom wf layer cluster => a.val.val)
    (Sym2.mk _ _) = Sym2.mk _ _
  rw [Sym2.map_mk]
  exact congrArg₂ Sym2.mk
    (data.incidence.eq_cSkeletonBondLowerCAtom_of_mem wf.linePathWellFormed bond.val.val
      _ (data.layerCSkeletonBondLowerCAtom_mem wf layer bond.val))
    (data.incidence.eq_cSkeletonBondUpperCAtom_of_mem wf.linePathWellFormed bond.val.val
      _ (data.layerCSkeletonBondUpperCAtom_mem wf layer bond.val))

-- Copied from `Section14ExactClusterSourceEmbedding.exact_endpoints_injective`.
theorem exact_endpoints_injective (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments)
    (layer : AtomLayer data.layers.bounds) (cluster : data.ExactLayerCluster layer) :
    Function.Injective (data.exactLayerClusterBondMultigraph wf layer cluster).endpoints := by
  intro first second same
  have rawSame := congrArg
    (Sym2.map (fun a : data.ExactLayerClusterCAtom wf layer cluster => a.val.val)) same
  rw [exact_edge_endpoints, exact_edge_endpoints] at rawSame
  have equal := Section14ClusterPieces.c_skeleton_endpoints_injective data.incidence
    wf.linePathWellFormed wf.parentAcyclic noTwo rawSame
  exact Subtype.ext (Subtype.ext equal)

namespace Setup

variable {data : MoleculeData} (X : Setup data)

/-- The decoded original atom of a standalone native atom lies in the piece. -/
theorem decode_mem {S' A : Finset data.incidence.Atom}
    (g : (generalCutOutputData (generalCutOutputData data X.wf S'ᶜ false)
      (generalCutOutputData_wellFormed data X.wf S'ᶜ false)
      (Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data X.wf S'ᶜ false a).val ∈ A))
      true).incidence.Atom) :
    (generalCutOutputAtomEquiv data X.wf S'ᶜ false
      (generalCutOutputAtomEquiv (generalCutOutputData data X.wf S'ᶜ false)
        (generalCutOutputData_wellFormed data X.wf S'ᶜ false)
        (Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data X.wf S'ᶜ false a).val ∈ A))
        true g).val).val ∈ A :=
  (Finset.mem_filter.mp (of_decide_eq_true (generalCutOutputAtomEquiv _ _ _ true g).property)).2

/-- The native atom of an original atom of the piece. -/
theorem exists_native {S' A : Finset data.incidence.Atom} (inside : A ⊆ S')
    {x : data.incidence.Atom} (hx : x ∈ A) :
    ∃ g : (generalCutOutputData (generalCutOutputData data X.wf S'ᶜ false)
      (generalCutOutputData_wellFormed data X.wf S'ᶜ false)
      (Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data X.wf S'ᶜ false a).val ∈ A))
      true).incidence.Atom,
      (generalCutOutputAtomEquiv data X.wf S'ᶜ false
        (generalCutOutputAtomEquiv (generalCutOutputData data X.wf S'ᶜ false)
          (generalCutOutputData_wellFormed data X.wf S'ᶜ false)
          (Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data X.wf S'ᶜ false a).val ∈ A))
          true g).val).val = x := by
  let atomsF := generalCutOutputAtomEquiv data X.wf S'ᶜ false
  have notOut : decide (x ∈ S'ᶜ) = false := by
    simp only [Finset.mem_compl, inside hx, not_true_eq_false, decide_false]
  let b := atomsF.symm ⟨x, notOut⟩
  have bVal : (atomsF b).val = x := congrArg Subtype.val (atomsF.apply_symm_apply _)
  have bIn : decide (b ∈ Finset.univ.filter (fun a => (atomsF a).val ∈ A)) = true := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bVal, hx, decide_true]
  let atomsG := generalCutOutputAtomEquiv (generalCutOutputData data X.wf S'ᶜ false)
    (generalCutOutputData_wellFormed data X.wf S'ᶜ false)
    (Finset.univ.filter (fun a => (atomsF a).val ∈ A)) true
  refine ⟨atomsG.symm ⟨b, bIn⟩, ?_⟩
  have gVal : (atomsG (atomsG.symm ⟨b, bIn⟩)).val = b := congrArg Subtype.val (atomsG.apply_symm_apply _)
  change (atomsF (atomsG (atomsG.symm ⟨b, bIn⟩)).val).val = x
  rw [gVal, bVal]

/-- The native decoding is injective. -/
theorem decode_injective {S' A : Finset data.incidence.Atom}
    {g g' : (generalCutOutputData (generalCutOutputData data X.wf S'ᶜ false)
      (generalCutOutputData_wellFormed data X.wf S'ᶜ false)
      (Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data X.wf S'ᶜ false a).val ∈ A))
      true).incidence.Atom}
    (same : (generalCutOutputAtomEquiv data X.wf S'ᶜ false
        (generalCutOutputAtomEquiv (generalCutOutputData data X.wf S'ᶜ false)
          (generalCutOutputData_wellFormed data X.wf S'ᶜ false)
          (Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data X.wf S'ᶜ false a).val ∈ A))
          true g).val).val =
      (generalCutOutputAtomEquiv data X.wf S'ᶜ false
        (generalCutOutputAtomEquiv (generalCutOutputData data X.wf S'ᶜ false)
          (generalCutOutputData_wellFormed data X.wf S'ᶜ false)
          (Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data X.wf S'ᶜ false a).val ∈ A))
          true g').val).val) : g = g' := by
  apply (generalCutOutputAtomEquiv _ _ _ true).injective
  apply Subtype.ext
  apply (generalCutOutputAtomEquiv data X.wf S'ᶜ false).injective
  exact Subtype.ext same

/-- An O-atom of the component is never owned by the root. -/
theorem owner_ne_root {a : data.incidence.Atom} (aIn : a ∈ X.atoms)
    (h : data.layers.atomLayer a = X.layer) (kind : data.incidence.atomKind a = .O) :
    X.owner ⟨⟨a, kind⟩, h⟩ ≠ X.root := by
  intro equal
  obtain ⟨other, _, lt⟩ := X.owner_joins aIn h kind
  rw [equal, X.order_spec.1] at lt
  exact Nat.not_lt_zero _ lt

/-- **The root piece is full.**  Every standalone native atom of the root
piece has degree four. -/
theorem native_root_degrees (full : data.IsFull) (regular : data.incidence.IsRegular)
    {S : Finset data.incidence.Atom} (fresh : X.Fresh S) (inside : X.atoms ⊆ S) :
    let S' := X.state S (X.order X.root)
    let A := X.piece (X.order X.root)
    let fixed := generalCutOutputData data X.wf S'ᶜ false
    let wfFixed := generalCutOutputData_wellFormed data X.wf S'ᶜ false
    let atomsF := generalCutOutputAtomEquiv data X.wf S'ᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ g : free.incidence.Atom, free.incidence.degreeIn Finset.univ g = 4 := by
  intro S' A fixed wfFixed atomsF B free g
  have pieceInside : A ⊆ S' := X.piece_subset_state inside _
  have law := p1218_stageFour_second_free_degree data X.wf regular S' A pieceInside g
  rw [law]
  have member := X.decode_mem g
  set x := (atomsF (generalCutOutputAtomEquiv fixed wfFixed B true g).val).val with xDef
  obtain ⟨xIn, xRank⟩ := Finset.mem_filter.mp member
  obtain ⟨xLayer, _⟩ := X.mem_atoms.mp xIn
  cases kind : data.incidence.atomKind x with
  | C =>
      have := X.degree_C full fresh xIn xLayer kind
      rwa [xRank] at this
  | O =>
      exfalso
      have owner := X.ownerOf_eq_of_mem_piece X.rootMember member xLayer
      rw [X.ownerOf_O xLayer kind] at owner
      exact X.owner_ne_root xIn xLayer kind owner

/-- **A non-root piece has one degree-three atom**, its joining O-atom; all
other standalone native atoms have degree four. -/
theorem native_nonroot_degrees (full : data.IsFull) (regular : data.incidence.IsRegular)
    {S : Finset data.incidence.Atom} (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters) (notRoot : c ≠ X.root) :
    let S' := X.state S (X.order c)
    let A := X.piece (X.order c)
    let fixed := generalCutOutputData data X.wf S'ᶜ false
    let wfFixed := generalCutOutputData_wellFormed data X.wf S'ᶜ false
    let atomsF := generalCutOutputAtomEquiv data X.wf S'ᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∃ joining : free.incidence.Atom, free.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ g : free.incidence.Atom, g ≠ joining → free.incidence.degreeIn Finset.univ g = 4 := by
  intro S' A fixed wfFixed atomsF B free
  have pieceInside : A ⊆ S' := X.piece_subset_state inside _
  obtain ⟨⟨p, c''⟩, ⟨joins, lt⟩, _⟩ := exactly_one_joiner data X.wf X.layer X.forest X.component
    X.root X.rootMember cMem notRoot
  have ownerP : X.owner p = c := X.owner_of_joins joins lt
  have pIn : p.1.1 ∈ X.atoms := by
    refine X.mem_atoms.mpr ⟨p.2, ?_⟩
    rw [X.ownerOf_O p.2 p.1.2]
    change data.exactLayerClusterToComponent X.layer (X.owner p) = X.component
    rw [ownerP]
    exact (data.mem_exactLayerClustersInComponent X.layer X.component _).mp cMem
  have pRank : X.ownerRank p.1.1 = X.order c := by
    rw [X.ownerRank_O p.2 p.1.2]
    exact congrArg X.order ownerP
  have pPiece : p.1.1 ∈ A := Finset.mem_filter.mpr ⟨pIn, pRank⟩
  obtain ⟨joining, joiningDecode⟩ := X.exists_native pieceInside pPiece
  refine ⟨joining, ?_, ?_⟩
  · rw [p1218_stageFour_second_free_degree data X.wf regular S' A pieceInside joining]
    change data.incidence.degreeIn S' (atomsF (generalCutOutputAtomEquiv fixed wfFixed B true joining).val).val = 3
    rw [joiningDecode]
    have := X.degree_O full regular fresh inside pIn p.2 p.1.2
    rwa [pRank] at this
  · intro g different
    rw [p1218_stageFour_second_free_degree data X.wf regular S' A pieceInside g]
    have member := X.decode_mem g
    set x := (atomsF (generalCutOutputAtomEquiv fixed wfFixed B true g).val).val with xDef
    obtain ⟨xIn, xRank⟩ := Finset.mem_filter.mp member
    obtain ⟨xLayer, _⟩ := X.mem_atoms.mp xIn
    cases kind : data.incidence.atomKind x with
    | C =>
        have := X.degree_C full fresh xIn xLayer kind
        rwa [xRank] at this
    | O =>
        exfalso
        apply different
        apply X.decode_injective
        rw [joiningDecode]
        exact X.O_unique cMem member pPiece kind p.1.2

/-- The standalone native piece has no C-bottom fixed end. -/
theorem native_noCBottom (full : data.IsFull) {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    (k : ℕ) :
    let S' := X.state S k
    let A := X.piece k
    let fixed := generalCutOutputData data X.wf S'ᶜ false
    let wfFixed := generalCutOutputData_wellFormed data X.wf S'ᶜ false
    let atomsF := generalCutOutputAtomEquiv data X.wf S'ᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    free.incidence.NoCBottomFixedEnd :=
  current_free_no_bottom data X.wf (X.state S k) (X.piece k) (X.noCBottom full fresh k)

/-- The standalone native piece is ov-connected. -/
theorem native_connected (regular : data.incidence.IsRegular) {S : Finset data.incidence.Atom}
    (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters) :
    let S' := X.state S (X.order c)
    let A := X.piece (X.order c)
    let fixed := generalCutOutputData data X.wf S'ᶜ false
    let wfFixed := generalCutOutputData_wellFormed data X.wf S'ᶜ false
    let atomsF := generalCutOutputAtomEquiv data X.wf S'ᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    free.incidence.IsOvConnected Finset.univ :=
  p1218_stageFour_second_free_ovConnected data X.wf regular (X.state S (X.order c))
    (X.piece (X.order c)) (X.piece_subset_state inside _) (X.piece_connected fresh cMem)

/-- **Rank.**  The exact cluster recollision number is at most the
recollision number of its standalone native piece. -/
theorem native_rank (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {S : Finset data.incidence.Atom} (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters) :
    let S' := X.state S (X.order c)
    let A := X.piece (X.order c)
    let fixed := generalCutOutputData data X.wf S'ᶜ false
    let wfFixed := generalCutOutputData_wellFormed data X.wf S'ᶜ false
    let atomsF := generalCutOutputAtomEquiv data X.wf S'ᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
    data.exactLayerClusterRecollisionNumber X.wf X.layer c ≤
      free.incidence.recollisionNumber wfFree.bondOrientation Finset.univ := by
  intro S' A fixed wfFixed atomsF B free wfFree
  have path := X.wf.linePathWellFormed
  have pieceInside : A ⊆ S' := X.piece_subset_state inside _
  let source := data.exactLayerClusterBondMultigraph X.wf X.layer c
  let target := free.incidence.cSkeletonBondMultigraph wfFree.linePathWellFormed
  have vertexMem (a : data.ExactLayerClusterCAtom X.wf X.layer c) : a.val.val.val ∈ A := by
    let line := data.exactLayerCAtomLine X.wf X.layer a.val
    have lineC : data.exactLayerClusterOfLine X.layer line = c := a.property
    have lineMem : data.exactLayerClusterOfLine X.layer line ∈ X.D.clusters := by
      rw [lineC]; exact cMem
    have member := X.mem_piece_of_line line lineMem a.val.2 a.val.1.2
      (data.atomOnLine_exactLayerCAtomLine X.wf X.layer a.val)
    rw [lineC] at member
    exact member
  let originalVertices : data.ExactLayerClusterCAtom X.wf X.layer c ↪
      {a : data.incidence.CAtom // a.val ∈ A} := {
    toFun := fun a => ⟨a.val.val, vertexMem a⟩
    inj' := by
      intro a b same
      have original : a.val.val = b.val.val :=
        congrArg (fun x : {a : data.incidence.CAtom // a.val ∈ A} => x.val) same
      exact Subtype.ext (Subtype.ext original) }
  obtain ⟨nativeVertices, _, nativeAdjacent⟩ :=
    current_free_c_embedding data X.wf regular S' A pieceInside
  let vertices := originalVertices.trans nativeVertices
  have simple := exact_endpoints_injective data X.wf noTwo X.layer c
  have adjacentIn (bond : data.ExactLayerClusterBond X.wf X.layer c) :
      data.incidence.proposition1218OvAdjacentIn S'
        (data.layerCSkeletonBondLowerEndpoint X.wf X.layer bond.val).val.val
        (data.layerCSkeletonBondUpperEndpoint X.wf X.layer bond.val).val.val := by
    let u := (data.layerCSkeletonBondLowerEndpoint X.wf X.layer bond.val).val.val
    let v := (data.layerCSkeletonBondUpperEndpoint X.wf X.layer bond.val).val.val
    let segment := data.incidence.orientedCSkeletonEdge path bond.val.val.val
    have uTop := (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondLowerCAtom_mem X.wf X.layer bond.val)
    have vBottom := (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondUpperCAtom_mem X.wf X.layer bond.val)
    obtain ⟨f, fa, fSide, fEdge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp uTop
    obtain ⟨r, ra, rSide, rEdge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp vBottom
    have sameEnds : data.incidence.SameMaximalOvSegment segment.lastEdge segment.firstEdge :=
      data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment bond.val.val.val
        (data.incidence.lastEdge_mem_segment path bond.val.val.val)
        (data.incidence.firstEdge_mem_segment path bond.val.val.val)
    have vSeg : v ∈ data.incidence.segmentAtoms (data.incidence.portEdge f) := by
      rw [fEdge]
      exact mem_segmentAtoms_of_edgeAt data.incidence
        (data.incidence.sameMaximalOvSegment_symm sameEnds) vBottom
    have different : v ≠ data.incidence.portAtom f := by
      intro equal
      have owner : data.incidence.portAtom r = data.incidence.portAtom f := ra.trans equal
      have kind : data.incidence.atomKind (data.incidence.portAtom r) = .C := by
        rw [ra]; exact (data.layerCSkeletonBondUpperEndpoint X.wf X.layer bond.val).val.property
      apply data.incidence.not_both_sides_on_segment_of_cAtom path X.wf.parentAcyclic owner kind rSide fSide
      rw [rEdge, fEdge]
      exact sameEnds
    have uLayer : data.layers.atomLayer u = X.layer :=
      (data.layerCSkeletonBondLowerEndpoint X.wf X.layer bond.val).property
    have uIn : u ∈ X.atoms := (Finset.mem_filter.mp (vertexMem
      ⟨data.layerCSkeletonBondLowerEndpoint X.wf X.layer bond.val, bond.property⟩)).1
    have intact := X.intact_of_line fresh (X.order c) uIn uLayer fa (by
      rw [X.portLine_cluster_C uLayer
        (data.layerCSkeletonBondLowerEndpoint X.wf X.layer bond.val).val.property fa,
        X.ownerOf_C uLayer (data.layerCSkeletonBondLowerEndpoint X.wf X.layer bond.val).val.property]
      exact (congrArg X.order bond.property).ge)
    have adjacent := ovAdjacentIn_of_mem_segment data.incidence path X.wf.parentAcyclic vSeg different intact
    rw [fa] at adjacent
    exact adjacent
  have embedded : source.circuitRank ≤ target.circuitRank := by
    apply rank_le_from_edges source target vertices simple
    intro bond
    obtain ⟨native, nativeEnds⟩ := nativeAdjacent
      (originalVertices ⟨data.layerCSkeletonBondLowerEndpoint X.wf X.layer bond.val, bond.property⟩)
      (originalVertices ⟨data.layerCSkeletonBondUpperEndpoint X.wf X.layer bond.val,
        (data.exactLayerClusterOfCAtom_lower_eq_upper X.wf X.layer bond.val).symm.trans bond.property⟩)
      (adjacentIn bond)
    exact ⟨native, nativeEnds⟩
  exact embedded.trans ((ActualSkeletonRawRankBound.circuitRank_skeleton_le_atomBond free.incidence
    wfFree.linePathWellFormed wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts).trans_eq
      (Boltzmann.Molecule.section14_whole_bond_rank_eq_recollisionNumber free.incidence
        wfFree.bondOrientation))

end Setup

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
