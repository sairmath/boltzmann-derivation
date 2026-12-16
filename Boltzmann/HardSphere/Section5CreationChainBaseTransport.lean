module

public import Boltzmann.HardSphere.Section5OriginalCreationTraceConstruction
public import Boltzmann.Molecule.ODeletionLineCoherentNormalForm

/-!
# Retain the actual creation chain under its proved original-base isomorphism

Only the concrete target naming of the first deletion is changed. The same
surgery site, all physical labels and the complete edge ancestry are kept.
The zero-step chain uses the renamed base itself, with its exact isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.ODeletion
open Classical
noncomputable section

/-- Postcompose a genuine surgery with its exact terminal data isomorphism.
Every carrier map and every original end/link field is transported. -/
def postcomposeTargetIso {source target renamed : MoleculeData}
    (deletion : ODeletion source target) (iso : MoleculeDataIso target renamed) :
    ODeletion source renamed where
  sourceWellFormed := deletion.sourceWellFormed
  targetWellFormed := iso.wellFormed deletion.targetWellFormed
  site := deletion.site
  firstReplacement := iso.incidenceIso.edgeEquiv deletion.firstReplacement
  secondReplacement := iso.incidenceIso.edgeEquiv deletion.secondReplacement
  replacements_ne := iso.incidenceIso.edgeEquiv.injective.ne deletion.replacements_ne
  edgeMap := iso.incidenceIso.edgeEquiv ∘ deletion.edgeMap
  edgeMap_first_lower := congrArg iso.incidenceIso.edgeEquiv deletion.edgeMap_first_lower
  edgeMap_first_upper := congrArg iso.incidenceIso.edgeEquiv deletion.edgeMap_first_upper
  edgeMap_second_lower := congrArg iso.incidenceIso.edgeEquiv deletion.edgeMap_second_lower
  edgeMap_second_upper := congrArg iso.incidenceIso.edgeEquiv deletion.edgeMap_second_upper
  edgeMap_surjective := iso.incidenceIso.edgeEquiv.surjective.comp deletion.edgeMap_surjective
  edgeMap_eq_iff first second := iso.incidenceIso.edgeEquiv.injective.eq_iff.trans
    (deletion.edgeMap_eq_iff first second)
  atomEquiv := deletion.atomEquiv.trans iso.incidenceIso.atomEquiv
  survivingEdgeEquiv := deletion.survivingEdgeEquiv.trans
    (iso.incidenceIso.edgeEquiv.subtypeEquiv (fun edge => by
      constructor
      · rintro ⟨first, second⟩
        exact ⟨fun same => first (iso.incidenceIso.edgeEquiv.injective same),
          fun same => second (iso.incidenceIso.edgeEquiv.injective same)⟩
      · rintro ⟨first, second⟩
        exact ⟨fun same => first (congrArg iso.incidenceIso.edgeEquiv same),
          fun same => second (congrArg iso.incidenceIso.edgeEquiv same)⟩))
  survivingEdgeEquiv_coe edge := congrArg iso.incidenceIso.edgeEquiv (deletion.survivingEdgeEquiv_coe edge)
  portEquiv := deletion.portEquiv.trans iso.incidenceIso.portEquiv
  lineEquiv := deletion.lineEquiv.trans iso.incidenceIso.lineEquiv
  linkEquiv := deletion.linkEquiv.trans iso.incidenceIso.linkEquiv
  atomKind_map atom := (iso.incidenceIso.atomKind_map _).trans (deletion.atomKind_map atom)
  survivingEdgeForm_map edge := (iso.incidenceIso.edgeForm_map _).trans (deletion.survivingEdgeForm_map edge)
  firstReplacementForm := by
    rw [iso.incidenceIso.edgeForm_map]
    exact deletion.firstReplacementForm
  secondReplacementForm := by
    rw [iso.incidenceIso.edgeForm_map]
    exact deletion.secondReplacementForm
  portAtom_map port := (iso.incidenceIso.portAtom_map _).trans
    (congrArg iso.incidenceIso.atomEquiv (deletion.portAtom_map port))
  portSide_map port := (iso.incidenceIso.portSide_map _).trans (deletion.portSide_map port)
  portEdge_map port := (iso.incidenceIso.portEdge_map _).trans
    (congrArg iso.incidenceIso.edgeEquiv (deletion.portEdge_map port))
  lineOfEdge_map edge := (iso.incidenceIso.lineOfEdge_map _).trans
    (congrArg iso.incidenceIso.lineEquiv (deletion.lineOfEdge_map edge))
  bounds_eq := deletion.bounds_eq.trans iso.bounds_eq
  atomLayer_map atom := by
    apply Subtype.ext
    change (renamed.layers.atomLayer (iso.incidenceIso.atomEquiv (deletion.atomEquiv atom))).val = _
    rw [iso.atomLayer_map, deletion.atomLayer_map, AtomLayer.val_cast, AtomLayer.val_cast]
  startLayer_map line := by
    apply Subtype.ext
    change (renamed.layers.startLayer (iso.incidenceIso.lineEquiv (deletion.lineEquiv line))).val = _
    rw [iso.startLayer_map, deletion.startLayer_map, AtomLayer.val_cast, AtomLayer.val_cast]
  finishLayer_map line := by
    apply FinishLayer.exactCode_injective
    change FinishLayer.exactCode (renamed.layers.finishLayer
      (iso.incidenceIso.lineEquiv (deletion.lineEquiv line))) = _
    rw [iso.finishLayer_map, deletion.finishLayer_map, FinishLayer.exactCode_cast, FinishLayer.exactCode_cast]
  bottomEndEquiv := deletion.bottomEndEquiv.trans iso.incidenceIso.bottomEndEquiv
  bottomEndEquiv_edge edge := congrArg iso.incidenceIso.edgeEquiv (deletion.bottomEndEquiv_edge edge)
  topEndEquiv := deletion.topEndEquiv.trans iso.incidenceIso.topEndEquiv
  topEndEquiv_edge edge := congrArg iso.incidenceIso.edgeEquiv (deletion.topEndEquiv_edge edge)
  linkEnds_map link := by
    change renamed.links.linkEnds (iso.incidenceIso.linkEquiv (deletion.linkEquiv link)) = _
    rw [iso.linkEnds_map, deletion.linkEnds_map, Sym2.map_map]
    rfl
  sameMaximalOvSegment_iff first second :=
    (iso.incidenceIso.sameMaximalOvSegment_map_iff _ _).trans
      (deletion.sameMaximalOvSegment_iff first second)

end
end Boltzmann.Molecule.ODeletion

namespace Boltzmann.HardSphere.LabeledOCreationChain
open Classical Boltzmann.Molecule
noncomputable section

/-- Rename only the base of the actual chain, preserving the original
expanded target up to its exact physical isomorphism and retaining the
complete edge-to-base map. No additional creation is inserted. -/
theorem exists_transportBaseIso
    {start renamed target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (baseIso : PhysicalLabeledMoleculeIso start renamed) :
    ∃ (result : LabeledMolecule) (targetIso : PhysicalLabeledMoleculeIso target result)
      (transported : LabeledOCreationChain renamed result),
      (∀ edge, transported.edgeToStart (targetIso.dataIso.incidenceIso.edgeEquiv edge) =
        baseIso.dataIso.incidenceIso.edgeEquiv (chain.edgeToStart edge)) ∧
      transported.originalEdgePairs = chain.originalEdgePairs.map
        (Sym2.map baseIso.dataIso.incidenceIso.edgeEquiv) := by
  induction chain with
  | nil =>
      exact ⟨renamed, baseIso, .nil, fun _ => rfl, rfl⟩
  | @snoc current target prior created ih =>
      obtain ⟨middle, middleIso, priorMoved, edgeReader, pairsReader⟩ := ih
      let movedCreation : LabeledOCreation middle target := {
        creation := created.creation.postcomposeTargetIso middleIso.dataIso
        labels_eq := by
          apply LineLabeling.ext
          intro line
          exact (created.label_map line).trans (middleIso.label_map (created.creation.lineEquiv line)).symm }
      let moved := priorMoved.snoc movedCreation
      refine ⟨target, PhysicalLabeledMoleculeIso.refl target, moved, ?_, ?_⟩
      · intro edge
        exact edgeReader (created.creation.edgeMap edge)
      · change priorMoved.originalEdgePairs ++
          [Sym2.mk (priorMoved.edgeToStart (middleIso.dataIso.incidenceIso.edgeEquiv created.creation.firstReplacement))
            (priorMoved.edgeToStart (middleIso.dataIso.incidenceIso.edgeEquiv created.creation.secondReplacement))] = _
        rw [edgeReader, edgeReader, pairsReader]
        change _ = (prior.originalEdgePairs ++ _).map _
        rw [List.map_append]
        rfl

end
end Boltzmann.HardSphere.LabeledOCreationChain
