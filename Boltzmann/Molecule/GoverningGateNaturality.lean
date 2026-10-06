module

public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.AssociatedIntegralNaturality
public import Boltzmann.Molecule.TrajectoryPieceTransport

/-!
# The finite Definition-3.17 governing test under molecule isomorphism

Source: locked arXiv:2408.07818v3, complete printed pages 28--34,
especially Definition 3.17 and Footnote 6 on printed page 30.

The completed atom subset and the two-branch relative view are transported
literally. Actual parent paths give descendant covariance, including removal
of the atom itself. The remaining C-atom condition and physical pair's
incidence then give the exact finite gate and Boolean equality.

The normalized charts are explicitly compatible; arbitrary stored charts
are not identified. No selected oracle views, history-local reductions,
Footnote-6 layer choices, governing contexts or prescribed trajectories are
claimed equal. No such objects are chosen or constructed here. The finite
test retains its C-atom requirement even without a global C-molecule premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Boltzmann.HardSphere

noncomputable section

variable {source target : MoleculeData} (iso : MoleculeDataIso source target)

private theorem isDescendant_map_iff (descendant ancestor : source.incidence.Atom) :
    target.incidence.IsDescendant (iso.incidenceIso.atomEquiv descendant)
        (iso.incidenceIso.atomEquiv ancestor) ↔
      source.incidence.IsDescendant descendant ancestor := by
  change Relation.ReflTransGen target.incidence.Parent _ _ ↔
    Relation.ReflTransGen source.incidence.Parent _ _
  constructor
  · intro h
    have hp := Relation.ReflTransGen.lift iso.incidenceIso.atomEquiv.symm
      (fun _ _ hparent => iso.incidenceIso.symm.parent hparent) _ _ h
    change Relation.ReflTransGen source.incidence.Parent
      (iso.incidenceIso.atomEquiv.symm (iso.incidenceIso.atomEquiv ancestor))
      (iso.incidenceIso.atomEquiv.symm (iso.incidenceIso.atomEquiv descendant)) at hp
    simpa only [Equiv.symm_apply_apply] using hp
  · intro h
    exact Relation.ReflTransGen.lift iso.incidenceIso.atomEquiv
      (fun _ _ hparent => iso.incidenceIso.parent hparent) _ _ h

/-- The exact proper-descendant finite set is mapped, including the
erasure of the ancestor atom itself. -/
theorem properDescendantsOf_map (atom : source.incidence.Atom) :
    (properDescendantsOf source atom).map iso.incidenceIso.atomEquiv.toEmbedding =
      properDescendantsOf target (iso.incidenceIso.atomEquiv atom) := by
  classical
  ext candidate
  obtain ⟨candidate, rfl⟩ := iso.incidenceIso.atomEquiv.surjective candidate
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_properDescendantsOf,
    iso.incidenceIso.atomEquiv.injective.ne_iff, iso.isDescendant_map_iff]

/-- Readiness is the actual remaining-C-atom and all-proper-descendants
test on the mapped completed subset. -/
theorem isEnabledNextCollisionAtom_map_iff
    (completed : AtomSubmolecule source) (atom : source.incidence.Atom) :
    IsEnabledNextCollisionAtom target
        (completed.map iso.incidenceIso.atomEquiv.toEmbedding)
        (iso.incidenceIso.atomEquiv atom) ↔
      IsEnabledNextCollisionAtom source completed atom := by
  classical
  rw [IsEnabledNextCollisionAtom, IsEnabledNextCollisionAtom,
    iso.incidenceIso.atomKind_map, ← iso.properDescendantsOf_map]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.map_subset_map]

private theorem normalizedParticlePairIntersectsAtAtom_map_iff
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (pair : DistinctParticlePair source.incidence.lineCount)
    (atom : source.incidence.Atom) :
    NormalizedParticlePairIntersectsAtAtom target targetLabels
        (distinctLabelPairCongr iso.lineFinEquiv pair) (iso.incidenceIso.atomEquiv atom) ↔
      NormalizedParticlePairIntersectsAtAtom source sourceLabels pair atom := by
  constructor
  · rintro ⟨first, second, hpair, hfirst, hsecond⟩
    obtain ⟨first, rfl⟩ := iso.incidenceIso.lineEquiv.surjective first
    obtain ⟨second, rfl⟩ := iso.incidenceIso.lineEquiv.surjective second
    refine ⟨first, second, ?_,
      (iso.incidenceIso.atomOnLine_iff atom first).mp hfirst,
      (iso.incidenceIso.atomOnLine_iff atom second).mp hsecond⟩
    apply (sym2CongrEquiv iso.lineFinEquiv).injective
    change Sym2.map iso.lineFinEquiv pair.1 =
      Sym2.map iso.lineFinEquiv (Sym2.mk (sourceLabels first) (sourceLabels second))
    simpa only [distinctLabelPairCongr_coe, Sym2.map_mk,
      compatible first, compatible second] using hpair
  · rintro ⟨first, second, hpair, hfirst, hsecond⟩
    refine ⟨iso.incidenceIso.lineEquiv first, iso.incidenceIso.lineEquiv second, ?_,
      iso.incidenceIso.atomOnLine hfirst, iso.incidenceIso.atomOnLine hsecond⟩
    change Sym2.map iso.lineFinEquiv pair.1 = _
    rw [hpair, Sym2.map_mk, compatible first, compatible second]

/-- The literal finite next-atom gate is invariant for compatible charts,
the actual mapped completed subset and the actual unordered particle pair. -/
theorem moleculePrescribedGate_map_iff
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (completed : AtomSubmolecule source)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    MoleculePrescribedGate target targetLabels
        (completed.map iso.incidenceIso.atomEquiv.toEmbedding)
        (distinctLabelPairCongr iso.lineFinEquiv pair) ↔
      MoleculePrescribedGate source sourceLabels completed pair := by
  constructor
  · rintro ⟨atom, hready, hpair⟩
    obtain ⟨atom, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
    exact ⟨atom, (iso.isEnabledNextCollisionAtom_map_iff completed atom).mp hready,
      (iso.normalizedParticlePairIntersectsAtAtom_map_iff
        sourceLabels targetLabels compatible pair atom).mp hpair⟩
  · rintro ⟨atom, hready, hpair⟩
    exact ⟨iso.incidenceIso.atomEquiv atom,
      (iso.isEnabledNextCollisionAtom_map_iff completed atom).mpr hready,
      (iso.normalizedParticlePairIntersectsAtAtom_map_iff
        sourceLabels targetLabels compatible pair atom).mpr hpair⟩

/-- Transport only the displayed relative view: outside remains outside,
and a completed atom subset is mapped by the actual atom equivalence. -/
def mapPrefixReductionView (view : CMoleculePrefixReductionView source) :
    CMoleculePrefixReductionView target :=
  match view with
  | .outsideAmbient => .outsideAmbient
  | .submolecule completed => .submolecule (completed.map iso.incidenceIso.atomEquiv.toEmbedding)

/-- The genuine Boolean test commutes with the explicitly transported view.
This does not compare two independently selected oracle views. -/
theorem decide_moleculePrescribedGateForReductionView_map
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (view : CMoleculePrefixReductionView source)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    ((by classical exact decide (MoleculePrescribedGateForReductionView target targetLabels
        (iso.mapPrefixReductionView view) (distinctLabelPairCongr iso.lineFinEquiv pair))) :
        Bool) =
      (by classical exact decide (MoleculePrescribedGateForReductionView source sourceLabels
        view pair)) := by
  classical
  cases view with
  | outsideAmbient => rfl
  | submolecule completed =>
      simp only [mapPrefixReductionView, MoleculePrescribedGateForReductionView,
        iso.moleculePrescribedGate_map_iff sourceLabels targetLabels compatible completed pair]

end

end Boltzmann.Molecule.MoleculeDataIso
