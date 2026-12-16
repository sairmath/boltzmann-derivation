module

public import Boltzmann.Estimates.ActualExceptionalLineSurvival
public import Boltzmann.Estimates.ActualFiniteLayerRefinement

/-!
# Original per-layer line exceptions for a completed actual refinement

Proposition 12.9(7), proof Part 3, printed pages 137--139. Induct the
existing nonrepeating ORIGINAL layer list. Only the queried layer's own
block contributes exceptional lines. All other blocks preserve every
queried-layer atom through their literal retained-atom maps, and earlier
blocks preserve that layer's ORIGINAL integer rho.

The SAME actual target and prefix are retained. No query-step counter,
reordered execution, target-family, forest, rank, or survival certificate
is assumed. The query need not occur in the list. Empty blocks, atom-free
lines and repeated encounters with the same particle line are retained.
The global thin-index consumer and Proposition 12.9(8) remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

private theorem c2664_cast_trans {first middle last : LayerBounds}
    (before : first = middle) (after : middle = last) (layer : AtomLayer first) :
    AtomLayer.cast after (AtomLayer.cast before layer) =
      AtomLayer.cast (before.trans after) layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

private theorem c2664_cast_ne {first second : LayerBounds}
    (bounds : first = second) {a b : AtomLayer first} (different : a ≠ b) :
    AtomLayer.cast bounds a ≠ AtomLayer.cast bounds b := by
  intro same
  apply different
  apply Subtype.ext
  simpa only [AtomLayer.val_cast] using congrArg Subtype.val same

private theorem c2664_retained_append {source middle : MoleculeData}
    (first : ODeletionPrefix source middle) :
    ∀ {target : MoleculeData} (rest : ODeletionPrefix middle target)
      (atom : target.incidence.Atom),
      (ActualProfileCutTree.P818.ODeletionPrefixAppend.append first rest).retainedAtomEmbedding atom =
        first.retainedAtomEmbedding (rest.retainedAtomEmbedding atom) := by
  induction first with
  | done _ _ =>
      intro target rest atom
      rfl
  | step deletion tail ih =>
      intro target rest atom
      change (deletion.atomEquiv.symm
        ((ActualProfileCutTree.P818.ODeletionPrefixAppend.append tail rest).retainedAtomEmbedding
          atom)).val = _
      exact congrArg (fun value => (deletion.atomEquiv.symm value).val) (ih rest atom)

private theorem c2664_retained_layer {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (query : AtomLayer source.layers.bounds)
    {original : source.incidence.Atom} (atom : target.incidence.Atom)
    (read : trace.retainedAtomEmbedding atom = original)
    (member : source.layers.atomLayer original = query) :
    target.layers.atomLayer atom = AtomLayer.cast trace.bounds_eq query := by
  obtain ⟨bounds, layerRead⟩ := trace.atomLayer_retainedAtomEmbedding
  apply Subtype.ext
  have actual := congrArg Subtype.val (layerRead atom)
  simpa only [read, member, AtomLayer.val_cast] using actual

private theorem c2664_off_block {source target : MoleculeData}
    (block : ODeletionPrefix source target) :
    ∀ (refined query : AtomLayer source.layers.bounds),
      block.IsExactLayerRefining refined → refined ≠ query →
      ∀ atom : source.incidence.Atom, source.layers.atomLayer atom = query →
        ∃ finalAtom : target.incidence.Atom, block.retainedAtomEmbedding finalAtom = atom := by
  induction block with
  | done _ _ =>
      intro refined query _ _ atom _
      exact ⟨atom, rfl⟩
  | @step source middle target first rest ih =>
      intro refined query refines different atom member
      have outside : source.layers.atomLayer first.site.atom ≠ query :=
        fun equal => different (refines.1.symm.trans equal)
      let original : source.incidence.AtomIn (source.layers.atomsAt query) :=
        ⟨atom, (source.layers.mem_atomsAt query atom).mpr member⟩
      let next := first.offLayerAtomEquiv query outside original
      have nextMember : middle.layers.atomLayer next.val =
          AtomLayer.cast first.bounds_eq query :=
        (middle.layers.mem_atomsAt _ next.val).mp next.property
      obtain ⟨finalAtom, read⟩ := ih (AtomLayer.cast first.bounds_eq refined)
        (AtomLayer.cast first.bounds_eq query) refines.2.2
        (c2664_cast_ne first.bounds_eq different) next.val nextMember
      refine ⟨finalAtom, ?_⟩
      change (first.atomEquiv.symm (rest.retainedAtomEmbedding finalAtom)).val = atom
      rw [read]
      exact congrArg Subtype.val
        ((first.offLayerAtomEquiv query outside).symm_apply_apply original)

private theorem c2664_off_list {bounds : LayerBounds} (layers : List (AtomLayer bounds)) :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (boundsEq : bounds = source.layers.bounds),
      trace.IsCompletedOriginalLayerRefinement boundsEq layers →
      ∀ query : AtomLayer bounds, query ∉ layers →
        ∀ atom : source.incidence.Atom,
          source.layers.atomLayer atom = AtomLayer.cast boundsEq query →
          ∃ finalAtom : target.incidence.Atom, trace.retainedAtomEmbedding finalAtom = atom := by
  induction layers with
  | nil =>
      intro source target trace boundsEq completed query _ atom member
      cases trace with
      | done _ _ => exact ⟨atom, rfl⟩
      | step first rest =>
          change rest.stepCount + 1 = 0 at completed
          omega
  | cons layer layers ih =>
      intro source target trace boundsEq completed query absent atom member
      obtain ⟨middle, block, rest, same, refines, _, remaining⟩ := completed
      subst trace
      have different : layer ≠ query :=
        fun equal => absent (List.mem_cons.mpr (Or.inl equal.symm))
      obtain ⟨next, read⟩ := c2664_off_block block
        (AtomLayer.cast boundsEq layer) (AtomLayer.cast boundsEq query)
        refines (c2664_cast_ne boundsEq different) atom member
      have nextMember : middle.layers.atomLayer next =
          AtomLayer.cast (boundsEq.trans block.bounds_eq) query :=
        (c2664_retained_layer block (AtomLayer.cast boundsEq query) next read member).trans
          (c2664_cast_trans boundsEq block.bounds_eq query)
      obtain ⟨finalAtom, finalRead⟩ := ih rest (boundsEq.trans block.bounds_eq) remaining
        query (fun present => absent (List.mem_cons.mpr (Or.inr present))) next nextMember
      refine ⟨finalAtom, ?_⟩
      rw [c2664_retained_append, finalRead, read]

private theorem c2664_completed {bounds : LayerBounds} (layers : List (AtomLayer bounds)) :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (boundsEq : bounds = source.layers.bounds),
      trace.IsCompletedOriginalLayerRefinement boundsEq layers → layers.Nodup →
      ∀ query : AtomLayer bounds,
        ∃ exceptional : Finset source.incidence.Line,
          (exceptional.card : ℤ) ≤ 2 * source.incidence.recollisionNumber
            trace.source_wellFormed.bondOrientation
            (source.layers.atomsAt (AtomLayer.cast boundsEq query)) ∧
          ∀ line : source.incidence.Line, line ∉ exceptional →
            ∀ atom : source.incidence.Atom,
              source.layers.atomLayer atom = AtomLayer.cast boundsEq query →
              source.incidence.AtomOnLine atom line →
              ∃ finalAtom : target.incidence.Atom,
                trace.retainedAtomEmbedding finalAtom = atom := by
  classical
  induction layers with
  | nil =>
      intro source target trace boundsEq completed _ query
      cases trace with
      | done data wf =>
          refine ⟨∅, ?_, ?_⟩
          · simp only [Finset.card_empty, Nat.cast_zero]
            exact mul_nonneg (by omega) (RawIncidence.recollisionNumber_nonneg _ _ _)
          · intro line _ atom _ _
            exact ⟨atom, rfl⟩
      | step first rest =>
          change rest.stepCount + 1 = 0 at completed
          omega
  | cons layer layers ih =>
      intro source target trace boundsEq completed nodup query
      obtain ⟨middle, block, rest, same, refines, _, remaining⟩ := completed
      subst trace
      by_cases sameLayer : layer = query
      · subst query
        obtain ⟨exceptional, ownBound, ownSurvival⟩ := block.exists_exceptionalLines_retainedAtoms
        have ownBudget := block.stepCount_le_original_layer_recollision
          (AtomLayer.cast boundsEq layer) refines
        refine ⟨exceptional, ?_, ?_⟩
        · have integerBound : (exceptional.card : ℤ) ≤ 2 * (block.stepCount : ℤ) := by
            exact_mod_cast ownBound
          exact integerBound.trans (mul_le_mul_of_nonneg_left ownBudget (by omega))
        · intro line outside atom member incident
          obtain ⟨next, read⟩ := ownSurvival line outside atom incident
          have nextMember : middle.layers.atomLayer next =
              AtomLayer.cast (boundsEq.trans block.bounds_eq) layer :=
            (c2664_retained_layer block (AtomLayer.cast boundsEq layer) next read member).trans
              (c2664_cast_trans boundsEq block.bounds_eq layer)
          obtain ⟨finalAtom, finalRead⟩ := c2664_off_list layers rest
            (boundsEq.trans block.bounds_eq) remaining layer (List.nodup_cons.mp nodup).1
            next nextMember
          refine ⟨finalAtom, ?_⟩
          rw [c2664_retained_append, finalRead, read]
      · obtain ⟨later, laterBound, laterSurvival⟩ := ih rest
          (boundsEq.trans block.bounds_eq) remaining (List.nodup_cons.mp nodup).2 query
        let pulled := later.map block.lineEquiv.symm.toEmbedding
        have different : AtomLayer.cast boundsEq layer ≠ AtomLayer.cast boundsEq query :=
          c2664_cast_ne boundsEq sameLayer
        have rhoSame : middle.incidence.recollisionNumber block.target_wellFormed.bondOrientation
            (middle.layers.atomsAt (AtomLayer.cast (boundsEq.trans block.bounds_eq) query)) =
            source.incidence.recollisionNumber block.source_wellFormed.bondOrientation
              (source.layers.atomsAt (AtomLayer.cast boundsEq query)) := by
          simpa only [c2664_cast_trans] using
            block.original_layer_recollisionNumber_eq_of_refining_ne
              (AtomLayer.cast boundsEq layer) (AtomLayer.cast boundsEq query) refines different
        refine ⟨pulled, ?_, ?_⟩
        · change ((later.map block.lineEquiv.symm.toEmbedding).card : ℤ) ≤ _
          rw [Finset.card_map]
          exact laterBound.trans_eq (congrArg (fun value : ℤ => 2 * value) rhoSame)
        · intro line outside atom member incident
          have notLater : block.lineEquiv line ∉ later := by
            intro present
            apply outside
            exact Finset.mem_map.mpr
              ⟨block.lineEquiv line, present, block.lineEquiv.symm_apply_apply line⟩
          obtain ⟨next, read⟩ := c2664_off_block block
            (AtomLayer.cast boundsEq layer) (AtomLayer.cast boundsEq query)
            refines different atom member
          have nextMember : middle.layers.atomLayer next =
              AtomLayer.cast (boundsEq.trans block.bounds_eq) query :=
            (c2664_retained_layer block (AtomLayer.cast boundsEq query) next read member).trans
              (c2664_cast_trans boundsEq block.bounds_eq query)
          have nextIncident : middle.incidence.AtomOnLine next (block.lineEquiv line) :=
            (block.atomOnLine_retainedAtomEmbedding_iff next line).mpr (by
              simpa only [read] using incident)
          obtain ⟨finalAtom, finalRead⟩ :=
            laterSurvival (block.lineEquiv line) notLater next nextMember nextIncident
          refine ⟨finalAtom, ?_⟩
          rw [c2664_retained_append, finalRead, read]

/-- For any completed nonrepeating list of ORIGINAL refinement layers,
at most twice the ORIGINAL queried-layer rho lines can lose a queried-layer
atom. Every such atom on every other original line is the exact image of
the SAME actual prefix's retained-atom reader. The query need not be refined.
No whole-prefix same-layer, total-rho substitute, target-family, forest,
survival or exception-count premise is used. -/
theorem exists_exceptionalLines_retainedLayerAtoms_of_completed
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layers : List (AtomLayer source.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (nodup : layers.Nodup) (query : AtomLayer source.layers.bounds) :
    ∃ exceptional : Finset source.incidence.Line,
      (exceptional.card : ℤ) ≤ 2 * source.incidence.recollisionNumber
        trace.source_wellFormed.bondOrientation (source.layers.atomsAt query) ∧
      ∀ line : source.incidence.Line, line ∉ exceptional →
        ∀ atom : source.incidence.Atom, source.layers.atomLayer atom = query →
          source.incidence.AtomOnLine atom line →
          ∃ finalAtom : target.incidence.Atom, trace.retainedAtomEmbedding finalAtom = atom :=
  c2664_completed layers trace rfl completed nodup query

/-- A layer absent from the actual completed ORIGINAL list loses no atom.
The preimage uses the SAME prefix's actual retained-atom decoder. No
Nodup, fullness, forest, zero-component or count hypothesis is needed. -/
theorem retainedLayerAtom_survives_of_completed_not_mem
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layers : List (AtomLayer source.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (query : AtomLayer source.layers.bounds) (absent : query ∉ layers)
    (atom : source.incidence.Atom) (member : source.layers.atomLayer atom = query) :
    ∃ finalAtom : target.incidence.Atom, trace.retainedAtomEmbedding finalAtom = atom :=
  c2664_off_list layers trace rfl completed query absent atom member

end

end Boltzmann.Molecule.ODeletionPrefix
