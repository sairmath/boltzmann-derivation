module

public import Boltzmann.Molecule.ActualCReductionIncidenceComparison
public import Boltzmann.Molecule.AllODeletionLayerCutDecoration
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism
public import Boltzmann.Molecule.Cutting.ToyLayerCutStructure

/-!
# Exact temporal-cut comparison from actual common physical reductions

Delete O atoms in the original whole molecule and take its native layer.
Independently delete O atoms in the original native layer. If actual C
reductions of these two concrete targets represent the same trajectory
with the original inherited particle names, physical incidence is derived
from that trajectory. Their original roots and complete unordered links
then agree by the actual deletion and temporal-cut decoration readers.

No target data isomorphism, atom/edge incidence square, root normalization,
link omission or local deletion/cut commutation is assumed. The actual
reductions and their physical names remain explicit inputs. Constructing
those inputs on the Figure 11 source-piece history is a separate consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem finishCode {source target : MoleculeData}
    (deletion : AllODeletion source target) (line : source.incidence.Line) :
    FinishLayer.exactCode (target.layers.finishLayer (deletion.lineEquiv line)) =
      FinishLayer.exactCode (source.layers.finishLayer line) := by
  induction deletion with
  | done => rfl
  | @step _ _ target first rest ih =>
      change FinishLayer.exactCode
        (target.layers.finishLayer (rest.lineEquiv (first.lineEquiv line))) = _
      rw [ih, first.finishLayer_map, FinishLayer.exactCode_cast]

/-- The two actual reductions, with their inherited physical particles,
yield a COMPLETE data isomorphism. All roots and original initial-link
endpoints are derived from the real source; neither is normalized away. -/
theorem exists_actualLayerCut_sourceAllO_dataIso
    {d N : ℕ} {source target localTarget : MoleculeData}
    (deletion : AllODeletion source target) (full : source.IsFull)
    (layer : AtomLayer source.layers.bounds)
    (localDeletion : AllODeletion
      (source.layerCutMoleculeData deletion.source_wellFormed layer) localTarget)
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction
      (target.layerCutMoleculeData deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)) epsilon gamma tau)
    (s : AssociatedTopologicalReduction localTarget epsilon gamma tau)
    (particles : localTarget.incidence.Line ≃ Fin N)
    (localPhysical : ∀ line, s.lineParticle line = particles line)
    (nativePhysical : ∀ line, r.lineParticle line =
      particles (localDeletion.lineEquiv
        ((deletion.layerCutOriginalLineEquiv layer).symm line))) :
    ∃ iso : MoleculeDataIso
        (target.layerCutMoleculeData deletion.target_wellFormed
          (AtomLayer.cast deletion.bounds_eq layer)) localTarget,
      iso.incidenceIso.lineEquiv =
        (deletion.layerCutOriginalLineEquiv layer).symm.trans localDeletion.lineEquiv ∧
      iso.incidenceIso.linkEquiv =
        (deletion.layerCutOriginalLinkEquiv layer).symm.trans localDeletion.linkEquiv ∧
      ∀ atom, s.events.eventTime (iso.incidenceIso.atomEquiv atom) =
        r.events.eventTime atom := by
  let original := source.layerCutMoleculeData deletion.source_wellFormed layer
  let native := target.layerCutMoleculeData deletion.target_wellFormed
    (AtomLayer.cast deletion.bounds_eq layer)
  let lineMap := (deletion.layerCutOriginalLineEquiv layer).symm.trans localDeletion.lineEquiv
  let linkMap := (deletion.layerCutOriginalLinkEquiv layer).symm.trans localDeletion.linkEquiv
  have cutBounds : native.layers.bounds = original.layers.bounds := by
    change target.layerCutBounds (AtomLayer.cast deletion.bounds_eq layer) =
      source.layerCutBounds layer
    unfold MoleculeData.layerCutBounds
    simp only [AtomLayer.val_cast]
  have bounds : native.layers.bounds = localTarget.layers.bounds :=
    cutBounds.trans localDeletion.bounds_eq
  have nativeC : native.IsCMolecule :=
    target.toy_layerCut_isCMolecule deletion.target_wellFormed
      deletion.target_isCMolecule (AtomLayer.cast deletion.bounds_eq layer)
  have nativeFull : native.IsFull :=
    target.toy_layerCut_isFull deletion.target_wellFormed
      (deletion.target_isFull full) (AtomLayer.cast deletion.bounds_eq layer)
  have localFull : localTarget.IsFull :=
    localDeletion.target_isFull
      (source.toy_layerCut_isFull deletion.source_wellFormed full layer)
  obtain ⟨raw, physical, clocks, links⟩ := exists_actualFullC_incidenceIso
    r s nativeC localDeletion.target_isCMolecule nativeFull localFull bounds
    (lineMap.trans particles) particles nativePhysical localPhysical linkMap
  have lines : raw.lineEquiv = lineMap := by
    apply Equiv.ext
    intro line
    exact particles.injective (physical line)
  have lower : localTarget.layers.bounds.ellLo = layer.1 := by
    rw [← localDeletion.bounds_eq]
    rfl
  have upper : localTarget.layers.bounds.ellHi = layer.1 := by
    rw [← localDeletion.bounds_eq]
    rfl
  have atomLayers (atom : native.incidence.Atom) :
      (localTarget.layers.atomLayer (raw.atomEquiv atom)).1 =
        (native.layers.atomLayer atom).1 := by
    have lo := (localTarget.layers.atomLayer (raw.atomEquiv atom)).lower_le
    have hi := (localTarget.layers.atomLayer (raw.atomEquiv atom)).le_upper
    change (localTarget.layers.atomLayer (raw.atomEquiv atom)).1 =
      (AtomLayer.cast deletion.bounds_eq layer).1
    rw [AtomLayer.val_cast]
    omega
  have starts (line : native.incidence.Line) :
      (localTarget.layers.startLayer (raw.lineEquiv line)).1 =
        (native.layers.startLayer line).1 := by
    rw [lines]
    change (localTarget.layers.startLayer
      (localDeletion.lineEquiv ((deletion.layerCutOriginalLineEquiv layer).symm line))).1 =
        (AtomLayer.cast deletion.bounds_eq layer).1
    rw [localDeletion.startLayer_val_lineEquiv, AtomLayer.val_cast]
    rfl
  have finishes (line : native.incidence.Line) :
      FinishLayer.exactCode (localTarget.layers.finishLayer (raw.lineEquiv line)) =
        FinishLayer.exactCode (native.layers.finishLayer line) := by
    have inherited := deletion.layerCutOriginalLineEquiv_finishCode layer
      ((deletion.layerCutOriginalLineEquiv layer).symm line)
    rw [Equiv.apply_symm_apply] at inherited
    rw [lines]
    exact (finishCode localDeletion _).trans inherited.symm
  have endpoints (link : native.incidence.Link) :
      localTarget.links.linkEnds (raw.linkEquiv link) =
        Sym2.map raw.bottomEndEquiv (native.links.linkEnds link) := by
    apply (raw.linkEnds_map_iff_linkLines_map native.links localTarget.links
      r.moleculeWellFormed.lineEndWellFormed s.moleculeWellFormed.lineEndWellFormed link).mpr
    rw [lines, links]
    let originalLink := (deletion.layerCutOriginalLinkEquiv layer).symm link
    let originalPair := original.links.linkLines
      localDeletion.source_wellFormed.lineEndWellFormed originalLink
    have inherited := deletion.layerCutOriginalLinkEquiv_linkLines layer originalLink
    rw [Equiv.apply_symm_apply] at inherited
    calc
      _ = Sym2.map localDeletion.lineEquiv originalPair :=
        localDeletion.linkLines_lineEquiv originalLink
      _ = Sym2.map lineMap
          (Sym2.map (deletion.layerCutOriginalLineEquiv layer) originalPair) := by
        rw [Sym2.map_map]
        apply congrArg (fun reader => Sym2.map reader originalPair)
        funext originalLine
        change localDeletion.lineEquiv originalLine =
          localDeletion.lineEquiv ((deletion.layerCutOriginalLineEquiv layer).symm
            (deletion.layerCutOriginalLineEquiv layer originalLine))
        exact congrArg localDeletion.lineEquiv
          ((deletion.layerCutOriginalLineEquiv layer).symm_apply_apply originalLine).symm
      _ = _ := congrArg (Sym2.map lineMap) inherited.symm
  exact ⟨{
    incidenceIso := raw
    bounds_eq := bounds
    atomLayer_map := atomLayers
    startLayer_map := starts
    finishLayer_map := finishes
    linkEnds_map := endpoints }, lines, links, clocks⟩

end
end Boltzmann.Molecule.AllODeletion
