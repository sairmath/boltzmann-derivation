module

public import Boltzmann.Estimates.Prop1217ExactForestChoiceOne
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexRegions

/-!
# Choice1 descent on the literal parent-convex free output

Reflect only the actual Parent descent into the immediate source. Its
exact forest produces the C-chain. Convexity keeps the chain atoms in the
same selected carrier, and true ov-visibility transports each segment to
the literal free output. No output forest or descendant-chain premise is
assumed; no deletion-prefix strengthening is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem parent_iff
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ n n', F.incidence.OvParent n n' ↔ data.incidence.OvParent (decode n) (decode n') := by
  intro F atoms decode n n'
  let ports := generalCutOutputPortEquiv data wf A true
  obtain ⟨_, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  constructor
  · rintro ⟨upper, lower, upperAt, lowerAt, chain⟩
    obtain ⟨p, owner, side, edge⟩ := F.incidence.exists_port_of_edgeAtAtomOnSide upperAt
    have sees : F.incidence.SeesAtom p n' := Or.inl ⟨side, lower, lowerAt, by rw [edge]; exact chain⟩
    have originalSees := (p1218_actual_free_output_seesAtom_iff data wf A p n').mp sees
    have originalOwner : data.incidence.portAtom (ports p).val = decode n :=
      (owners p).trans (congrArg decode owner)
    have originalSide : data.incidence.portSide (ports p).val = .bottom := (sides p).symm.trans side
    exact originalOwner ▸ data.incidence.ovParent_of_seesAtom_bottom originalSide originalSees
  · rintro ⟨upper, lower, upperAt, lowerAt, chain⟩
    obtain ⟨p, owner, side, edge⟩ := data.incidence.exists_port_of_edgeAtAtomOnSide upperAt
    have inside : data.incidence.portAtom p ∈ A := by
      rw [owner]
      exact of_decide_eq_true (atoms n).property
    let fp : F.incidence.Port := ports.symm ⟨p, by simpa using inside⟩
    have read : (ports fp).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
    have nativeOwner : F.incidence.portAtom fp = n := by
      apply atoms.injective
      apply Subtype.ext
      change decode (F.incidence.portAtom fp) = decode n
      exact (owners fp).symm.trans ((congrArg data.incidence.portAtom read).trans owner)
    have nativeSide : F.incidence.portSide fp = .bottom := by
      rw [sides fp, read]
      exact side
    have sees : data.incidence.SeesAtom p (decode n') :=
      Or.inl ⟨side, lower, lowerAt, by rw [edge]; exact chain⟩
    have nativeSees : F.incidence.SeesAtom fp n' := by
      apply (p1218_actual_free_output_seesAtom_iff data wf A fp n').mpr
      change data.incidence.SeesAtom (ports fp).val (decode n')
      rw [read]
      exact sees
    exact nativeOwner ▸ F.incidence.ovParent_of_seesAtom_bottom nativeSide nativeSees

/-- The original exact forest produces the named Choice1 descent input
on the very same actual free output used for the primitive/strong bad family. -/
theorem q1217_actual_free_choice_one_descent
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let F := generalCutOutputData data wf A true
    F.incidence.DescendantOvParentChain F.layers := by
  intro F n n' q same direct descendant last qC
  let atoms := generalCutOutputAtomEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  have sourceDirect := (parent_iff data wf A n n').mp direct
  have sourceLast := (parent_iff data wf A q n').mp last
  have reflect : ∀ a b, Relation.TransGen F.incidence.Parent a b →
      Relation.TransGen data.incidence.Parent (decode a) (decode b) := by
    intro a b walk
    induction walk with
    | single edge => exact .single ((q1215_actual_free_convex_parent_iff data wf A convex _ _).mp edge)
    | tail _ edge ih => exact ih.tail ((q1215_actual_free_convex_parent_iff data wf A convex _ _).mp edge)
  have sourceDescent := reflect n q descendant
  obtain ⟨kinds, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have sourceKind : data.incidence.atomKind (decode q) = .C := (kinds q).symm.trans qC
  obtain ⟨chain, nonempty, allC, connected⟩ :=
    q1217_exact_forest_descendant_ov_parent_chain data wf forest
      (decode n) (decode n') (decode q) same sourceDirect sourceDescent sourceLast sourceKind
  have nIn : decode n ∈ A := of_decide_eq_true (atoms n).property
  have n'In : decode n' ∈ A := of_decide_eq_true (atoms n').property
  have ordered : List.Pairwise (Relation.TransGen data.incidence.Parent)
      (decode n :: chain ++ [decode n']) := by
    apply List.isChain_iff_pairwise.mp
    exact connected.imp (fun _ _ h => data.incidence.precedes_of_ovParent wf.linePathWellFormed h)
  obtain ⟨upper, tail⟩ := List.pairwise_cons.mp ordered
  have lower := (List.pairwise_append.mp tail).2.2
  have chainInside : ∀ a ∈ chain, a ∈ A := by
    intro a member
    exact convex (decode n) nIn (decode n') n'In a
      (upper a (List.mem_append.mpr (Or.inl member)))
      (lower a member (decode n') (by simp))
  let encode : data.incidence.Atom → F.incidence.Atom := fun a =>
    if h : a ∈ A then atoms.symm ⟨a, by simpa using h⟩ else n
  have decodeEncode (a : data.incidence.Atom) (inside : a ∈ A) : decode (encode a) = a := by
    simp only [encode, dite_eq_left inside, decode, Equiv.apply_symm_apply]
  have encodeDecode (a : F.incidence.Atom) : encode (decode a) = a := by
    apply atoms.injective
    apply Subtype.ext
    exact decodeEncode (decode a) (of_decide_eq_true (atoms a).property)
  have inside : ∀ a ∈ decode n :: chain ++ [decode n'], a ∈ A := by
    intro a member
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at member
    rcases member with (rfl | member) | rfl
    · exact nIn
    · exact chainInside a member
    · exact n'In
  have nativeConnected : List.IsChain
      (fun a b => F.incidence.OvParent (encode a) (encode b))
        (decode n :: chain ++ [decode n']) :=
    connected.imp_of_mem_imp (fun a b first second step => by
      apply (parent_iff data wf A (encode a) (encode b)).mpr
      change data.incidence.OvParent (decode (encode a)) (decode (encode b))
      rw [decodeEncode a (inside a first), decodeEncode b (inside b second)]
      exact step)
  have mapped := List.isChain_map_of_isChain encode (fun _ _ step => step) nativeConnected
  refine ⟨chain.map encode, fun empty => nonempty (List.map_eq_nil_iff.mp empty), ?_, ?_⟩
  · intro a member
    obtain ⟨b, before, rfl⟩ := List.mem_map.mp member
    rw [kinds]
    change data.incidence.atomKind (decode (encode b)) = .C
    rw [decodeEncode b (chainInside b before)]
    exact allC b before
  · simpa only [List.map_cons, List.map_append, List.map_nil, encodeDecode] using mapped

end Boltzmann.HardSphere
