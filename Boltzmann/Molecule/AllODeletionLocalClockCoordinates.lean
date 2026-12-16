module

public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.Definition73RegularClockCoordinates
public import Boltzmann.Molecule.AllODeletionNormalForm

/-!
# Literal all-O-deletion coordinates in an arbitrary local clock

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11 and the final
paragraph of Definition 3.17, Definition 3.22 and Remark 3.24, and the
real coordinates of Definition 7.3, printed pages 28--30, 32--33 and 64--65.

The SUPPLIED complete deletion preserves the original layer bounds. Its
actual recursive state map commutes with the inverse all-edge clock change:
every phase is freely transported by the same real origin and every retained
atom time has that origin subtracted. The proof uses the genuine outgoing
edge representatives and retained atom inverses at every deletion step.

The final reader decodes EVERY target atom through the existing C-atom
equivalence back to its literal original C-atom. No new molecule, deletion,
labeling, trajectory or clock is chosen. Arbitrary real origins, empty atom
carriers, atom-free lines and the zero-step deletion remain included.

No regularity, time-domain, positivity, fullness or alignment hypothesis is
needed. These are coordinate identities, not a prescribed reduction, oracle
acceptance, input-weight identity or a nonnegative-axis time translation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private theorem oneStepStateTransport_clockOrigin_symm
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    deletion.definition73RealAssociatedStateTransport
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state) =
      (definition73AllEdgeClockOriginMeasurableEquiv origin).symm
        (deletion.definition73RealAssociatedStateTransport state) := by
  apply Prod.ext
  · funext targetEdge
    obtain ⟨edge, rfl⟩ := deletion.upperRepresentativeEdgeEquiv.surjective targetEdge
    change deletion.upperRepresentativePhaseTransport
        (fun sourceEdge => Kinetic.freeTransport origin (state.1 sourceEdge))
        (deletion.edgeMap edge.1) =
      Kinetic.freeTransport origin
        (deletion.upperRepresentativePhaseTransport state.1 (deletion.edgeMap edge.1))
    rw [deletion.upperRepresentativePhaseTransport_apply_edgeMap,
      deletion.upperRepresentativePhaseTransport_apply_edgeMap]
  · funext atom
    rfl

namespace AllODeletion

variable {source target : MoleculeData} {d : ℕ}

/-- Every actual step preserves the whole layer-bound structure, hence so
does the supplied finite deletion, including its zero-step constructor. -/
private theorem retainedLayerBounds_eq (deletion : AllODeletion source target) :
    source.layers.bounds = target.layers.bounds := by
  induction deletion with
  | done _ _ _ => rfl
  | step first _ ih => exact first.bounds_eq.trans ih

/-- The actual deletion preserves the literal real local-clock origin for
every real width, without a positivity or first-layer assumption. -/
theorem definition73LocalClockOrigin_eq (deletion : AllODeletion source target)
    (width : ℝ) :
    (((target.layers.bounds.ellLo : ℝ) - 1) * width) =
      (((source.layers.bounds.ellLo : ℝ) - 1) * width) := by
  exact congrArg (fun bounds : LayerBounds => ((bounds.ellLo : ℝ) - 1) * width)
    (retainedLayerBounds_eq deletion).symm

/-- The actual deletion state map commutes with BOTH coordinates of the
inverse clock change, for every real origin and every original state. -/
theorem definition73RealAssociatedStateTransport_clockOrigin_symm
    (deletion : AllODeletion source target) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    deletion.definition73RealAssociatedStateTransport
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state) =
      (definition73AllEdgeClockOriginMeasurableEquiv origin).symm
        (deletion.definition73RealAssociatedStateTransport state) := by
  induction deletion with
  | done _ _ _ => rfl
  | step first rest ih =>
      change rest.definition73RealAssociatedStateTransport
          (first.definition73RealAssociatedStateTransport
            ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state)) =
        (definition73AllEdgeClockOriginMeasurableEquiv origin).symm
          (rest.definition73RealAssociatedStateTransport
            (first.definition73RealAssociatedStateTransport state))
      rw [oneStepStateTransport_clockOrigin_symm first origin state]
      exact ih (first.definition73RealAssociatedStateTransport state)

private theorem transportedTime_cAtomEquiv
    (deletion : AllODeletion source target) :
    ∀ (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
      (atom : source.incidence.CAtom),
      (deletion.definition73RealAssociatedStateTransport state).2
          (deletion.cAtomEquiv atom).1 = state.2 atom.1 := by
  induction deletion with
  | done _ _ _ =>
      intro state atom
      rfl
  | step first rest ih =>
      intro state atom
      change (rest.definition73RealAssociatedStateTransport
          (first.definition73RealAssociatedStateTransport state)).2
          (rest.cAtomEquiv (first.cAtomEquiv atom)).1 = state.2 atom.1
      rw [ih (first.definition73RealAssociatedStateTransport state) (first.cAtomEquiv atom)]
      change state.2 (first.atomEquiv.symm
        (first.atomEquiv ⟨atom.1, first.cAtom_ne_site atom⟩)).1 = state.2 atom.1
      rw [Equiv.symm_apply_apply]

/-- Every target atom reads the SAME original retained C-atom clock minus
the literal real origin. The target C-kind is derived from the deletion,
not supplied as a new assumption or selected by physical collision pairs. -/
theorem definition73RealAssociatedStateTransport_clockOrigin_symm_atomTime
    (deletion : AllODeletion source target) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (atom : target.incidence.Atom) :
    ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm
        (deletion.definition73RealAssociatedStateTransport state)).2 atom =
      state.2 (deletion.cAtomEquiv.symm
        ⟨atom, deletion.target_isCMolecule atom⟩).1 - origin := by
  change (deletion.definition73RealAssociatedStateTransport state).2 atom - origin = _
  have reader := transportedTime_cAtomEquiv deletion state
    (deletion.cAtomEquiv.symm ⟨atom, deletion.target_isCMolecule atom⟩)
  rw [Equiv.apply_symm_apply] at reader
  exact congrArg (fun time : ℝ => time - origin) reader

end AllODeletion

end

end Boltzmann.Molecule
