module

public import Boltzmann.Molecule.ActualZeroComponentPrefix
public import Boltzmann.Molecule.ActualOffLayerClusterRank
public import Boltzmann.Estimates.ActualFiniteLayerRefinement

/-!
# The same zero-component fiber through completed multi-layer refinement

Proposition 12.9, proof Part 1(ii) and Part 3, printed pages 138--139.
For an off-layer deletion, actual retained atoms and occurring lines give
both directions of complete-layer connectivity. The existing exact
cluster bond-graph rank law then reflects the absence of a positive
cluster; a whole-layer rank identity is not used for that reflection.

Compose this law with the existing separating-step zero-component law
inside each actual block, then use the literal completed-block
factorization. The queried layer is arbitrary, including a layer not in
the refined list. The SAME prefix, target, line map and original owner
are retained. Empty lists and atom-free occurring lines are included.

This is a prerequisite for the original zero-thin count/root consumers,
not a new global thin-index construction or the full P12.9 conclusion.
The completed predicate retains each block's terminal separation; the
weaker zero-fiber invariant itself needs only its actual refining steps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private theorem c2659_eqvGen_map
    {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (map : α → β) (preserves : ∀ a b, r a b → s (map a) (map b))
    {a b : α} (connected : Relation.EqvGen r a b) :
    Relation.EqvGen s (map a) (map b) := by
  induction connected with
  | rel a b adjacent => exact Relation.EqvGen.rel _ _ (preserves a b adjacent)
  | refl => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ firstIH secondIH =>
      exact Relation.EqvGen.trans _ _ _ firstIH secondIH

private theorem c2659_offLayer_adjacent_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (a b : source.ExactLayerLine layer) :
    target.ExactLayerAdjacent (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerLineEquiv layer a) (deletion.exactLayerLineEquiv layer b) ↔
      source.ExactLayerAdjacent layer a b := by
  constructor
  · rintro ⟨targetAtom, inLayer, firstOn, secondOn⟩
    obtain ⟨atom, rfl⟩ := deletion.atomEquiv.surjective targetAtom
    have read := (deletion.atomOnExactLayerLine_atomEquiv_iff layer atom a).mp
      ⟨inLayer, firstOn⟩
    exact ⟨atom.val, read.1, read.2,
      (deletion.atomOnLine_atomEquiv_iff atom b.val).mp secondOn⟩
  · rintro ⟨atom, inLayer, firstOn, secondOn⟩
    have different : atom ≠ deletion.site.atom := by
      intro equal
      exact outside ((congrArg source.layers.atomLayer equal).symm.trans inLayer)
    let retained : RetainedODeletionAtom deletion.site := ⟨atom, different⟩
    have read := (deletion.atomOnExactLayerLine_atomEquiv_iff layer retained a).mpr
      ⟨inLayer, firstOn⟩
    exact ⟨deletion.atomEquiv retained, read.1, read.2,
      (deletion.atomOnLine_atomEquiv_iff retained b.val).mpr secondOn⟩

private theorem c2659_offLayer_component_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (a b : source.ExactLayerLine layer) :
    source.ExactSameLayerComponent layer a b ↔
      target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerLineEquiv layer a) (deletion.exactLayerLineEquiv layer b) := by
  let lines := deletion.exactLayerLineEquiv layer
  constructor
  · intro connected
    exact c2659_eqvGen_map lines
      (fun p q adjacent =>
        (c2659_offLayer_adjacent_iff deletion layer outside p q).mpr adjacent) connected
  · intro connected
    have reflects : ∀ p q : target.ExactLayerLine (AtomLayer.cast deletion.bounds_eq layer),
        target.ExactLayerAdjacent (AtomLayer.cast deletion.bounds_eq layer) p q →
          source.ExactLayerAdjacent layer (lines.symm p) (lines.symm q) := by
      intro p q adjacent
      apply (c2659_offLayer_adjacent_iff deletion layer outside (lines.symm p) (lines.symm q)).mp
      change target.ExactLayerAdjacent (AtomLayer.cast deletion.bounds_eq layer)
        (lines (lines.symm p)) (lines (lines.symm q))
      simpa only [Equiv.apply_symm_apply] using adjacent
    have result : Relation.EqvGen (source.ExactLayerAdjacent layer)
        (lines.symm (lines a)) (lines.symm (lines b)) :=
      c2659_eqvGen_map lines.symm reflects connected
    simpa only [MoleculeData.ExactSameLayerComponent, Equiv.symm_apply_apply] using result

namespace ODeletion

/-- An actual deletion outside the queried layer preserves its complete
occurring-line fiber and reflects the absence of positive clusters through
the SAME exact cluster map and its proved pointwise integer-rank law. -/
theorem exactLayer_zero_component_preserved_of_site_ne
    {source target : MoleculeData} (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (a : source.ExactLayerLine layer)
    (targetZero : ¬ ∃ cluster ∈ target.exactLayerClustersInComponent
        (AtomLayer.cast deletion.bounds_eq layer)
        (target.exactLayerComponentOfLine (AtomLayer.cast deletion.bounds_eq layer)
          (deletion.exactLayerLineEquiv layer a)),
      0 < target.exactLayerClusterRecollisionNumber deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) cluster) :
    (¬ ∃ cluster ∈ source.exactLayerClustersInComponent layer
        (source.exactLayerComponentOfLine layer a),
      0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer cluster) ∧
    ∀ b : source.ExactLayerLine layer,
      source.ExactSameLayerComponent layer a b ↔
        target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
          (deletion.exactLayerLineEquiv layer a) (deletion.exactLayerLineEquiv layer b) := by
  constructor
  · rintro ⟨cluster, member, positive⟩
    revert member positive
    refine Quotient.inductionOn cluster ?_
    intro b member positive
    have same : source.exactLayerComponentOfLine layer b =
        source.exactLayerComponentOfLine layer a :=
      (source.mem_exactLayerClustersInComponent layer _ _).mp member
    have oldPath : source.ExactSameLayerComponent layer a b :=
      (source.exactLayerComponentOfLine_eq_iff layer a b).mp same.symm
    have path := (c2659_offLayer_component_iff deletion layer outside a b).mp oldPath
    apply targetZero
    refine ⟨target.exactLayerClusterOfLine (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer b), ?_, ?_⟩
    · apply (target.mem_exactLayerClustersInComponent _ _ _).mpr
      rw [target.exactLayerClusterToComponent_clusterOfLine]
      exact (target.exactLayerComponentOfLine_eq_iff _ _ _).mpr
        (Relation.EqvGen.symm _ _ path)
    · rw [← deletion.exactLayerClusterEquiv_clusterOfLine layer b,
        deletion.exactLayerClusterRecollisionNumber_map_of_site_ne layer outside]
      exact positive
  · exact c2659_offLayer_component_iff deletion layer outside a

end ODeletion

namespace ODeletionPrefix

private def c2659_zero (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (a : data.ExactLayerLine layer) : Prop :=
  ¬ ∃ cluster ∈ data.exactLayerClustersInComponent layer
      (data.exactLayerComponentOfLine layer a),
    0 < data.exactLayerClusterRecollisionNumber wf layer cluster

private def c2659_preserves {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (layer : AtomLayer source.layers.bounds) : Prop :=
  ∀ a : source.ExactLayerLine layer,
    c2659_zero target trace.target_wellFormed (AtomLayer.cast trace.bounds_eq layer)
      (trace.exactLayerLineEquiv layer a) →
    c2659_zero source trace.source_wellFormed layer a ∧
    ∀ b : source.ExactLayerLine layer,
      source.ExactSameLayerComponent layer a b ↔
        target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer a) (trace.exactLayerLineEquiv layer b)

private def c2659_lineCast {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second) :
    data.ExactLayerLine first ≃ data.ExactLayerLine second := by
  cases same
  exact Equiv.refl _

private theorem c2659_lineCast_val {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (line : data.ExactLayerLine first) :
    (c2659_lineCast same line).val = line.val := by
  cases same
  rfl

private theorem c2659_step_layer {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) :
    AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
      AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

private theorem c2659_step_line {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) (line : source.ExactLayerLine layer) :
    c2659_lineCast (c2659_step_layer first rest layer)
        (rest.exactLayerLineEquiv (AtomLayer.cast first.bounds_eq layer)
          (first.exactLayerLineEquiv layer line)) =
      (ODeletionPrefix.step first rest).exactLayerLineEquiv layer line := by
  apply Subtype.ext
  rw [c2659_lineCast_val, exactLayerLineEquiv_val,
    ODeletion.exactLayerLineEquiv_val, exactLayerLineEquiv_val]
  rfl

private theorem c2659_zero_cast (data : MoleculeData) (wf : data.WellFormed)
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (line : data.ExactLayerLine first) :
    c2659_zero data wf second (c2659_lineCast same line) ↔
      c2659_zero data wf first line := by
  cases same
  rfl

private theorem c2659_connected_cast (data : MoleculeData)
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (a b : data.ExactLayerLine first) :
    data.ExactSameLayerComponent second
        (c2659_lineCast same a) (c2659_lineCast same b) ↔
      data.ExactSameLayerComponent first a b := by
  cases same
  rfl

private theorem c2659_preserves_step {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds)
    (firstLaw : ∀ a : source.ExactLayerLine layer,
      c2659_zero middle first.targetWellFormed (AtomLayer.cast first.bounds_eq layer)
        (first.exactLayerLineEquiv layer a) →
      c2659_zero source first.sourceWellFormed layer a ∧
      ∀ b : source.ExactLayerLine layer,
        source.ExactSameLayerComponent layer a b ↔
          middle.ExactSameLayerComponent (AtomLayer.cast first.bounds_eq layer)
            (first.exactLayerLineEquiv layer a) (first.exactLayerLineEquiv layer b))
    (restLaw : c2659_preserves rest (AtomLayer.cast first.bounds_eq layer)) :
    c2659_preserves (.step first rest) layer := by
  intro a targetZero
  let nextLayer := AtomLayer.cast first.bounds_eq layer
  let nextA := first.exactLayerLineEquiv layer a
  have restZero : c2659_zero target rest.target_wellFormed
      (AtomLayer.cast rest.bounds_eq nextLayer) (rest.exactLayerLineEquiv nextLayer nextA) := by
    apply (c2659_zero_cast target rest.target_wellFormed
      (c2659_step_layer first rest layer) (rest.exactLayerLineEquiv nextLayer nextA)).mp
    rw [c2659_step_line first rest layer a]
    exact targetZero
  have remainder := restLaw nextA restZero
  have initial := firstLaw a remainder.1
  refine ⟨initial.1, ?_⟩
  intro b
  have restFiber := remainder.2 (first.exactLayerLineEquiv layer b)
  have castFiber := c2659_connected_cast target (c2659_step_layer first rest layer)
    (rest.exactLayerLineEquiv nextLayer nextA)
    (rest.exactLayerLineEquiv nextLayer (first.exactLayerLineEquiv layer b))
  rw [c2659_step_line first rest layer a, c2659_step_line first rest layer b] at castFiber
  exact (initial.2 b).trans (restFiber.trans castFiber.symm)

private theorem c2659_refining_before {source middle : MoleculeData}
    (block : ODeletionPrefix source middle) :
    ∀ {target : MoleculeData} (rest : ODeletionPrefix middle target)
      (refined query : AtomLayer source.layers.bounds),
      block.IsExactLayerRefining refined →
      c2659_preserves rest (AtomLayer.cast block.bounds_eq query) →
      c2659_preserves (ActualProfileCutTree.P818.ODeletionPrefixAppend.append block rest) query := by
  induction block with
  | done _ _ =>
      intro target rest refined query _ restLaw
      exact restLaw
  | @step source next middle first tail ih =>
      intro target rest refined query refines restLaw
      have tailLaw : c2659_preserves rest
          (AtomLayer.cast tail.bounds_eq (AtomLayer.cast first.bounds_eq query)) :=
        Eq.mp (congrArg (c2659_preserves rest) (c2659_step_layer first tail query).symm) restLaw
      have remainder := ih rest (AtomLayer.cast first.bounds_eq refined)
        (AtomLayer.cast first.bounds_eq query) refines.2.2 tailLaw
      apply c2659_preserves_step first
        (ActualProfileCutTree.P818.ODeletionPrefixAppend.append tail rest) query ?_ remainder
      intro a targetZero
      by_cases same : refined = query
      · subst query
        obtain ⟨p, q, pPositive, qPositive, _, connected, separated⟩ := refines.2.1
        exact first.exactLayer_zero_component_preserved_of_separating
          refined refines.1 p q pPositive qPositive connected separated a targetZero
      · have outside : source.layers.atomLayer first.site.atom ≠ query :=
          fun equal => same (refines.1.symm.trans equal)
        exact first.exactLayer_zero_component_preserved_of_site_ne query outside a targetZero

private theorem c2659_completed {bounds : LayerBounds}
    (layers : List (AtomLayer bounds)) :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (boundsEq : bounds = source.layers.bounds),
      trace.IsCompletedOriginalLayerRefinement boundsEq layers →
      ∀ query : AtomLayer source.layers.bounds, c2659_preserves trace query := by
  induction layers with
  | nil =>
      intro source target trace boundsEq completed query
      cases trace with
      | done _ _ => exact fun _ targetZero => ⟨targetZero, fun _ => Iff.rfl⟩
      | step first rest =>
          change rest.stepCount + 1 = 0 at completed
          omega
  | cons layer layers ih =>
      intro source target trace boundsEq completed query
      obtain ⟨middle, block, rest, same, refining, _terminal, remaining⟩ := completed
      subst trace
      exact c2659_refining_before block rest (AtomLayer.cast boundsEq layer) query refining
        (ih rest (boundsEq.trans block.bounds_eq) remaining (AtomLayer.cast block.bounds_eq query))

/-- The zero-positive-cluster owner of any queried ORIGINAL layer keeps
its entire occurring-line fiber through the SAME completed finite
multi-layer prefix. The target zero condition implies original zero;
every connectivity equivalence uses the existing actual prefix line map.
No same-layer predicate for the whole trace, forest/fullness, nonempty
carrier, nonrepetition or assumed target-preservation law is required. -/
theorem exactLayer_zero_component_preserved_of_completed
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layers : List (AtomLayer source.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (layer : AtomLayer source.layers.bounds) (a : source.ExactLayerLine layer)
    (targetZero : ¬ ∃ cluster ∈ target.exactLayerClustersInComponent
        (AtomLayer.cast trace.bounds_eq layer)
        (target.exactLayerComponentOfLine (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer a)),
      0 < target.exactLayerClusterRecollisionNumber trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer) cluster) :
    (¬ ∃ cluster ∈ source.exactLayerClustersInComponent layer
        (source.exactLayerComponentOfLine layer a),
      0 < source.exactLayerClusterRecollisionNumber trace.source_wellFormed layer cluster) ∧
    ∀ b : source.ExactLayerLine layer,
      source.ExactSameLayerComponent layer a b ↔
        target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer a) (trace.exactLayerLineEquiv layer b) :=
  c2659_completed layers trace rfl completed layer a targetZero

end ODeletionPrefix

end

end Boltzmann.Molecule
