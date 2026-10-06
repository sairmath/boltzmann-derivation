module

public import Boltzmann.Molecule.ActualODeletionPrefixReaders
public import Boltzmann.Molecule.OCreationDeletedClusters
public import Boltzmann.Molecule.Cutting.SegmentLinear
public import Boltzmann.Molecule.Cutting.StrongDegeneracy

/-!
# Primitive pairs reflect through the same actual O-deletion prefix

The directed O-serial path is preserved through each real splice. In the
reverse direction maximal-segment membership and directed acyclicity leave
only an unchanged edge or one actual splice fiber. Retained bottom/top
incidence orders the two edges of that fiber. The resulting ov-parent
equivalence reflects every hypothetical C-chain, since deletion removes
only O-atoms. This does not transport the strong pair's after-fixing fields.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem o_serial_step_map
    {source target : MoleculeData} (deletion : ODeletion source target)
    {lower upper : source.incidence.Edge}
    (step : source.incidence.OSerialNext lower upper) :
    Relation.ReflTransGen target.incidence.OSerialNext
      (deletion.edgeMap lower) (deletion.edgeMap upper) := by
  obtain ⟨atom, kind, serial⟩ := step
  by_cases atSite : atom = deletion.site.atom
  · subst atom
    rcases (deletion.site.bottom_edges lower).mp serial.1 with first | second
    · have upperEq := (source.incidence.serialAt_unique_of_same_line
        deletion.sourceWellFormed.linePathWellFormed deletion.site.first.serial serial
        (congrArg source.incidence.lineOfEdge first.symm)).2
      rw [first, ← upperEq, deletion.edgeMap_first_lower, deletion.edgeMap_first_upper]
    · have upperEq := (source.incidence.serialAt_unique_of_same_line
        deletion.sourceWellFormed.linePathWellFormed deletion.site.second.serial serial
        (congrArg source.incidence.lineOfEdge second.symm)).2
      rw [second, ← upperEq, deletion.edgeMap_second_lower, deletion.edgeMap_second_upper]
  · exact Relation.ReflTransGen.single
      ⟨deletion.atomEquiv ⟨atom, atSite⟩,
        (deletion.atomKind_map ⟨atom, atSite⟩).trans kind,
        deletion.serialAt_map atom atSite serial⟩

private theorem o_serial_path_map
    {source target : MoleculeData} (deletion : ODeletion source target)
    {lower upper : source.incidence.Edge}
    (path : Relation.ReflTransGen source.incidence.OSerialNext lower upper) :
    Relation.ReflTransGen target.incidence.OSerialNext
      (deletion.edgeMap lower) (deletion.edgeMap upper) := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.trans (o_serial_step_map deletion step)

private theorem o_serial_path_antisymm
    {M : RawIncidence} (path : M.LinePathWellFormed) {first last : M.Edge}
    (forward : Relation.ReflTransGen M.OSerialNext first last)
    (backward : Relation.ReflTransGen M.OSerialNext last first) : first = last := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp forward with equal | forward
  · exact equal.symm
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp backward with equal | backward
  · exact equal
  exact False.elim (OvSegment.LinePathWellFormed.oSerialNext_transGen_irrefl path first (forward.trans backward))

/-- One actual O-surgery preserves and reflects ov-parenthood at its
literal retained atom names; no ordinary-parent path replaces it. -/
theorem q97_oDeletion_ovParent_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (parent child : target.incidence.Atom) :
    target.incidence.OvParent parent child ↔
      source.incidence.OvParent (deletion.atomEquiv.symm parent).val
        (deletion.atomEquiv.symm child).val := by
  constructor
  · rintro ⟨upper, lower, bottom, top, nativePath⟩
    obtain ⟨upperLift, sourceBottom, upperMap⟩ :=
      deletion.exists_edgeAtAtomOnSide_of_target parent .bottom upper bottom
    obtain ⟨lowerLift, sourceTop, lowerMap⟩ :=
      deletion.exists_edgeAtAtomOnSide_of_target child .top lower top
    have native : Relation.ReflTransGen target.incidence.OSerialNext
        (deletion.edgeMap lowerLift) (deletion.edgeMap upperLift) := by
      simpa only [lowerMap, upperMap] using nativePath
    have same : source.incidence.SameMaximalOvSegment lowerLift upperLift :=
      (deletion.sameMaximalOvSegment_map_iff lowerLift upperLift).mp
        (Relation.ReflTransGen.mono (fun _ _ step => Or.inl step) _ _ native)
    refine ⟨upperLift, lowerLift, sourceBottom, sourceTop, ?_⟩
    rcases source.incidence.reflTransGen_oSerialNext_total
        deletion.sourceWellFormed.linePathWellFormed same with forward | backward
    · exact forward
    have mapsEqual : deletion.edgeMap upperLift = deletion.edgeMap lowerLift :=
      (o_serial_path_antisymm deletion.targetWellFormed.linePathWellFormed
        native (o_serial_path_map deletion backward)).symm
    have strandPath (strand : OStrandAt source.incidence deletion.site.atom)
        (upperMember : upperLift ∈ strand.edges) (lowerMember : lowerLift ∈ strand.edges) :
        Relation.ReflTransGen source.incidence.OSerialNext lowerLift upperLift := by
      have upperCases : upperLift = strand.lower ∨ upperLift = strand.upper := by
        simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] using upperMember
      have lowerCases : lowerLift = strand.lower ∨ lowerLift = strand.upper := by
        simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] using lowerMember
      have upperEq : upperLift = strand.upper := by
        rcases upperCases with equal | equal
        · exfalso
          exact (deletion.atomEquiv.symm parent).property
            (deletion.sourceWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
              sourceBottom (by simpa only [equal] using strand.serial.1))
        · exact equal
      have lowerEq : lowerLift = strand.lower := by
        rcases lowerCases with equal | equal
        · exact equal
        · exfalso
          exact (deletion.atomEquiv.symm child).property
            (deletion.sourceWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
              sourceTop (by simpa only [equal] using strand.serial.2.1))
      rw [lowerEq, upperEq]
      exact Relation.ReflTransGen.single (strand.oSerialNext deletion.site.isO)
    rcases (deletion.edgeMap_eq_iff upperLift lowerLift).mp mapsEqual with equal | first | second
    · rw [equal]
    · exact strandPath deletion.site.first first.1 first.2
    · exact strandPath deletion.site.second second.1 second.2
  · rintro ⟨upper, lower, bottom, top, path⟩
    refine ⟨deletion.edgeMap upper, deletion.edgeMap lower, ?_, ?_, o_serial_path_map deletion path⟩
    · have mapped := deletion.edgeAtAtomOnSide_map
        (deletion.atomEquiv.symm parent).val (deletion.atomEquiv.symm parent).property bottom
      change target.incidence.EdgeAtAtomOnSide
        (deletion.atomEquiv (deletion.atomEquiv.symm parent)) .bottom (deletion.edgeMap upper) at mapped
      simpa only [Equiv.apply_symm_apply] using mapped
    · have mapped := deletion.edgeAtAtomOnSide_map
        (deletion.atomEquiv.symm child).val (deletion.atomEquiv.symm child).property top
      change target.incidence.EdgeAtAtomOnSide
        (deletion.atomEquiv (deletion.atomEquiv.symm child)) .top (deletion.edgeMap lower) at mapped
      simpa only [Equiv.apply_symm_apply] using mapped

/-- The same partial prefix reflects and preserves directed ov-parenthood.
Retained O-atoms and an empty prefix are both included. -/
theorem q97_prefix_ovParent_iff
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ parent child : target.incidence.Atom,
      target.incidence.OvParent parent child ↔
        source.incidence.OvParent (trace.retainedAtomEmbedding parent)
          (trace.retainedAtomEmbedding child) := by
  induction trace with
  | done _ _ => intro parent child; rfl
  | step first rest ih =>
      intro parent child
      exact (ih parent child).trans (by
        simpa only [ODeletionPrefix.retainedAtomEmbedding, Function.Embedding.coeFn_mk] using
          q97_oDeletion_ovParent_iff first (rest.retainedAtomEmbedding parent)
            (rest.retainedAtomEmbedding child))

private theorem prefix_c_atom_survives
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ atom : source.incidence.Atom, source.incidence.atomKind atom = .C →
      ∃ retained : target.incidence.Atom, trace.retainedAtomEmbedding retained = atom := by
  induction trace with
  | done _ _ => intro atom _kind; exact ⟨atom, rfl⟩
  | step first rest ih =>
      intro atom kind
      have retained : atom ≠ first.site.atom := by
        intro equal
        have contrary := kind
        rw [equal, first.site.isO] at contrary
        cases contrary
      let middle := first.atomEquiv ⟨atom, retained⟩
      have middleKind : _ = AtomKind.C := (first.atomKind_map ⟨atom, retained⟩).trans kind
      obtain ⟨last, read⟩ := ih middle middleKind
      refine ⟨last, ?_⟩
      change (first.atomEquiv.symm (rest.retainedAtomEmbedding last)).val = atom
      rw [read]
      exact congrArg Subtype.val (first.atomEquiv.symm_apply_apply ⟨atom, retained⟩)

/-- A primitive pair of the actual target is primitive at the same
retained original atoms. Every possible original C-chain is transported;
neither a no-chain premise nor a strong geometry conclusion is supplied. -/
theorem q97_prefix_primitive_pair_reflection
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (parent child : target.incidence.Atom)
    (primitive : target.incidence.PrimitivePair target.layers parent child) :
    source.incidence.PrimitivePair source.layers (trace.retainedAtomEmbedding parent)
      (trace.retainedAtomEmbedding child) := by
  let decode := trace.retainedAtomEmbedding
  have sameLayer : source.layers.atomLayer (decode parent) = source.layers.atomLayer (decode child) := by
    obtain ⟨_bounds, layers⟩ := trace.atomLayer_retainedAtomEmbedding
    apply Subtype.ext
    simpa only [AtomLayer.val_cast] using congrArg Subtype.val
      ((layers parent).symm.trans (primitive.1.trans (layers child)))
  refine ⟨sameLayer, (q97_prefix_ovParent_iff trace parent child).mp primitive.2.1, ?_⟩
  rintro ⟨chain, nonempty, allC, connected⟩
  let encode (atom : source.incidence.Atom) : target.incidence.Atom :=
    if present : ∃ retained, decode retained = atom then Classical.choose present else parent
  have decodeEncode (atom : source.incidence.Atom) (present : ∃ retained, decode retained = atom) :
      decode (encode atom) = atom := by
    simp only [encode, dite_eq_left present]
    exact Classical.choose_spec present
  have encodeDecode (atom : target.incidence.Atom) : encode (decode atom) = atom := by
    apply decode.injective
    exact decodeEncode (decode atom) ⟨atom, rfl⟩
  have chainPresent (atom : source.incidence.Atom) (member : atom ∈ chain) :
      ∃ retained, decode retained = atom := prefix_c_atom_survives trace atom (allC atom member)
  have present : ∀ atom ∈ decode parent :: chain ++ [decode child], ∃ retained, decode retained = atom := by
    intro atom member
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at member
    rcases member with (rfl | member) | rfl
    · exact ⟨parent, rfl⟩
    · exact chainPresent atom member
    · exact ⟨child, rfl⟩
  have nativeConnected : List.IsChain
      (fun a b => target.incidence.OvParent (encode a) (encode b))
        (decode parent :: chain ++ [decode child]) :=
    connected.imp_of_mem_imp (fun a b first second step => by
      apply (q97_prefix_ovParent_iff trace (encode a) (encode b)).mpr
      change source.incidence.OvParent (decode (encode a)) (decode (encode b))
      rw [decodeEncode a (present a first), decodeEncode b (present b second)]
      exact step)
  have mapped := List.isChain_map_of_isChain encode (fun _ _ step => step) nativeConnected
  apply primitive.2.2
  refine ⟨chain.map encode, fun empty => nonempty (List.map_eq_nil_iff.mp empty), ?_, ?_⟩
  · intro atom member
    obtain ⟨original, before, rfl⟩ := List.mem_map.mp member
    rw [trace.atomKind_retainedAtomEmbedding]
    change source.incidence.atomKind (decode (encode original)) = .C
    rw [decodeEncode original (chainPresent original before)]
    exact allC original before
  · simpa only [List.map_cons, List.map_append, List.map_nil, encodeDecode] using mapped

end
end Boltzmann.HardSphere
