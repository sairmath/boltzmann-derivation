module

public import Boltzmann.Molecule.Section15RootPadding
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Genuine local contact data survive empty-root padding

Source: arXiv:2408.07818v3, (5.96)--(5.97), Definitions 3.8 and
3.22, and Definition 7.3. Empty root spectators add no atom or port.
Every original four-port presentation is therefore retained literally,
and its original incoming/outgoing phases and clock are unchanged.
Spectator edges read their own freely moving particle's virtual phase.

The state is constructed on the actual disjoint-union edge carrier; no
physical E law for the padded particle system is imposed. The theorem
transports the genuine regular-contact equations, not an indicator,
prescribed governing identity or final support assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical RawIncidence

variable (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
  (noLinks : M.data.incidence.linkCount = 0)

local notation "spectators" => section15RootSpectators ell (H \ M.labels.labelSet)
local notation "padded" => section15RootPadding M ell H noLinks

/-- All ports are old component ports, through their actual left inclusion. -/
def section15RootPaddingPortEquiv : M.data.incidence.Port ≃ (padded).data.incidence.Port := by
  letI : IsEmpty (spectators).data.incidence.Port :=
    ⟨fun port => (Identity.equivFin port).elim0⟩
  exact (Equiv.sumEmpty M.data.incidence.Port (spectators).data.incidence.Port).symm.trans
    (disjointUnionPortEquiv M.data.incidence (spectators).data.incidence)

private theorem port_atom (port : M.data.incidence.Port) :
    (padded).data.incidence.portAtom (section15RootPaddingPortEquiv M ell H noLinks port) =
      section15RootPaddingAtomEquiv M ell H noLinks (M.data.incidence.portAtom port) :=
  disjointUnion_portAtom_inl _ _ _

private theorem port_side (port : M.data.incidence.Port) :
    (padded).data.incidence.portSide (section15RootPaddingPortEquiv M ell H noLinks port) =
      M.data.incidence.portSide port := disjointUnion_portSide_inl _ _ _

private theorem port_mem (atom : M.data.incidence.Atom) (port : M.data.incidence.Port) (side : Side) :
    section15RootPaddingPortEquiv M ell H noLinks port ∈
      (padded).data.incidence.portsAtAtomOnSide (section15RootPaddingAtomEquiv M ell H noLinks atom) side ↔
    port ∈ M.data.incidence.portsAtAtomOnSide atom side := by
  rw [(padded).data.incidence.mem_portsAtAtomOnSide, M.data.incidence.mem_portsAtAtomOnSide,
    port_atom, port_side, (section15RootPaddingAtomEquiv M ell H noLinks).injective.eq_iff]

private theorem serial {atom : M.data.incidence.Atom} {bottom top : M.data.incidence.Port}
    (paired : M.data.incidence.Definition73SerialPairAt atom bottom top) :
    (padded).data.incidence.Definition73SerialPairAt
      (section15RootPaddingAtomEquiv M ell H noLinks atom)
      (section15RootPaddingPortEquiv M ell H noLinks bottom)
      (section15RootPaddingPortEquiv M ell H noLinks top) := by
  refine ⟨(port_mem M ell H noLinks atom bottom .bottom).mpr paired.1,
    (port_mem M ell H noLinks atom top .top).mpr paired.2.1, ?_⟩
  change (disjointUnion M.data.incidence (spectators).data.incidence).lineOfEdge
      ((disjointUnion M.data.incidence (spectators).data.incidence).portEdge (inlPort _ _ bottom)) =
    (disjointUnion M.data.incidence (spectators).data.incidence).lineOfEdge
      ((disjointUnion M.data.incidence (spectators).data.incidence).portEdge (inlPort _ _ top))
  rw [disjointUnion_portEdge_inl, disjointUnion_portEdge_inl,
    disjointUnion_lineOfEdge_inl, disjointUnion_lineOfEdge_inl, paired.2.2]

/-- Lift the original ordered four ports, retaining both serial pairings. -/
def section15RootPaddingPresentation {atom : M.data.incidence.Atom}
    (presentation : M.data.incidence.Definition73AtomBranchPresentation atom) :
    (padded).data.incidence.Definition73AtomBranchPresentation
      (section15RootPaddingAtomEquiv M ell H noLinks atom) where
  bottomFirst := section15RootPaddingPortEquiv M ell H noLinks presentation.bottomFirst
  bottomSecond := section15RootPaddingPortEquiv M ell H noLinks presentation.bottomSecond
  topFirst := section15RootPaddingPortEquiv M ell H noLinks presentation.topFirst
  topSecond := section15RootPaddingPortEquiv M ell H noLinks presentation.topSecond
  bottomFirst_mem := (port_mem M ell H noLinks _ _ .bottom).mpr presentation.bottomFirst_mem
  bottomSecond_mem := (port_mem M ell H noLinks _ _ .bottom).mpr presentation.bottomSecond_mem
  topFirst_mem := (port_mem M ell H noLinks _ _ .top).mpr presentation.topFirst_mem
  topSecond_mem := (port_mem M ell H noLinks _ _ .top).mpr presentation.topSecond_mem
  bottomFirst_ne_second := (section15RootPaddingPortEquiv M ell H noLinks).injective.ne
    presentation.bottomFirst_ne_second
  topFirst_ne_second := (section15RootPaddingPortEquiv M ell H noLinks).injective.ne
    presentation.topFirst_ne_second
  first_serial := serial M ell H noLinks presentation.first_serial
  second_serial := serial M ell H noLinks presentation.second_serial
  bottom_exhaustive port member := by
    obtain ⟨original, rfl⟩ := (section15RootPaddingPortEquiv M ell H noLinks).surjective port
    exact (presentation.bottom_exhaustive original
      ((port_mem M ell H noLinks _ _ .bottom).mp member)).imp
      (congrArg _) (congrArg _)
  top_exhaustive port member := by
    obtain ⟨original, rfl⟩ := (section15RootPaddingPortEquiv M ell H noLinks).surjective port
    exact (presentation.top_exhaustive original
      ((port_mem M ell H noLinks _ _ .top).mp member)).imp
      (congrArg _) (congrArg _)

/-- The actual all-edge state keeps old gap phases and clocks. A spectator
edge reads the virtual phase assigned to its own original particle line. -/
def section15RootPaddingState {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (spectatorPhases : (spectators).data.incidence.Line → PhasePoint d) :
    Definition73AllEdgeRealAssociatedVariables d (padded).data.incidence :=
  (fun edge => match (disjointUnionEdgeEquiv M.data.incidence (spectators).data.incidence).symm edge with
    | .inl original => state.1 original
    | .inr emptyEdge => spectatorPhases ((spectators).data.incidence.lineOfEdge emptyEdge),
   fun atom => state.2 ((section15RootPaddingAtomEquiv M ell H noLinks).symm atom))

theorem section15RootPaddingState_original_edge {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (spectatorPhases : (spectators).data.incidence.Line → PhasePoint d)
    (edge : M.data.incidence.Edge) :
    (section15RootPaddingState M ell H noLinks state spectatorPhases).1
        (inlEdge M.data.incidence (spectators).data.incidence edge) =
      state.1 edge := by
  simp only [section15RootPaddingState, inlEdge, Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply]

theorem section15RootPaddingState_spectator_edge {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (spectatorPhases : (spectators).data.incidence.Line → PhasePoint d)
    (edge : (spectators).data.incidence.Edge) :
    (section15RootPaddingState M ell H noLinks state spectatorPhases).1
        (inrEdge M.data.incidence (spectators).data.incidence edge) =
      spectatorPhases ((spectators).data.incidence.lineOfEdge edge) := by
  simp only [section15RootPaddingState, inrEdge, Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply]

theorem section15RootPaddingState_original_time {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (spectatorPhases : (spectators).data.incidence.Line → PhasePoint d)
    (atom : M.data.incidence.Atom) :
    (section15RootPaddingState M ell H noLinks state spectatorPhases).2
        (section15RootPaddingAtomEquiv M ell H noLinks atom) = state.2 atom := by
  simp only [section15RootPaddingState, Equiv.symm_apply_apply]

/-- Actual regular contact is preserved and reflected, with the same
strict sign, radius, C/O serial output and original clock. -/
theorem section15RootPaddingState_regular_iff {d : ℕ}
    {atom : M.data.incidence.Atom}
    (presentation : M.data.incidence.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (spectatorPhases : (spectators).data.incidence.Line → PhasePoint d) (epsilon : ℝ) :
    section15RootPaddingState M ell H noLinks state spectatorPhases ∈
      (section15RootPaddingPresentation M ell H noLinks presentation).definition73RegularContactStateSet epsilon ↔
    state ∈ presentation.definition73RegularContactStateSet epsilon := by
  have reader (port : M.data.incidence.Port) :
      (section15RootPaddingState M ell H noLinks state spectatorPhases).1
        ((padded).data.incidence.portEdge (section15RootPaddingPortEquiv M ell H noLinks port)) =
          state.1 (M.data.incidence.portEdge port) := by
    change (section15RootPaddingState M ell H noLinks state spectatorPhases).1
      ((disjointUnion M.data.incidence (spectators).data.incidence).portEdge (inlPort _ _ port)) = _
    rw [disjointUnion_portEdge_inl]
    exact section15RootPaddingState_original_edge M ell H noLinks state spectatorPhases _
  have kind : (padded).data.incidence.atomKind
      (section15RootPaddingAtomEquiv M ell H noLinks atom) = M.data.incidence.atomKind atom :=
    disjointUnion_atomKind_inl _ _ _
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
    RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
    section15RootPaddingPresentation, reader, section15RootPaddingState_original_time, kind]

end
end Boltzmann.Molecule
