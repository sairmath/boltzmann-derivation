module

public import Boltzmann.Molecule.Definition75SmallestOAtomIntegrationEdges
public import Boltzmann.Molecule.Definition75UpperRepresentativePhaseTransport

/-!
# Proposition 7.5: retained-port phase readers after smallest-O deletion

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the remaining variables in (7.14).

Both lower edges of the smallest O atom are free nonempty ends. Each has
exactly one port, at the deleted atom. Therefore every retained port uses an
edge different from both excluded lower representatives. The outgoing
representative phase transport consequently preserves its literal reader.

The final pair statements expose the retained source ports corresponding to
any target atom presentation. They do not assert that an arbitrary chosen
source presentation equals that transported presentation, identify atom
kernels, transport physical trajectories, or prove (7.13)--(7.16).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

local notation "target" => input.deletionResult.target
local notation "deletion" => input.deletionResult.deletion

private theorem retainedPort_edge_ne_free_edge_at_site
    (port : RetainedODeletionPort (deletion).site)
    (edge : source.incidence.Edge)
    (hfree : source.incidence.edgeForm edge = .nonemptyEnd .free)
    (hsite : source.incidence.EdgeAtAtomOnSide (deletion).site.atom .bottom edge) :
    source.incidence.portEdge port.1 ≠ edge := by
  intro hedge
  rcases (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp hsite with
    ⟨sitePort, hatom, _hside, hsiteEdge⟩
  have hsiteMem : sitePort ∈ source.incidence.portsOfEdge edge :=
    (source.incidence.mem_portsOfEdge edge sitePort).mpr hsiteEdge
  have hretainedMem : port.1 ∈ source.incidence.portsOfEdge edge :=
    (source.incidence.mem_portsOfEdge edge port.1).mpr hedge
  have hcard := input.wellFormed.linePathWellFormed.nonemptyEndArity
    edge .free hfree
  have hport : port.1 = sitePort :=
    (Finset.card_eq_one_iff_existsUnique.mp hcard).unique hretainedMem hsiteMem
  exact port.2 ((congrArg source.incidence.portAtom hport).trans hatom)

/-- A retained source port never reads the first lower edge, because that
free end has its unique port at the atom being deleted. -/
theorem retainedPort_edge_ne_first_lower
    (port : RetainedODeletionPort (deletion).site) :
    source.incidence.portEdge port.1 ≠ (deletion).site.first.lower := by
  apply input.retainedPort_edge_ne_free_edge_at_site port
    (deletion).site.first.lower
  · rw [input.deletionResult_site]
    exact input.site_first_lower_is_free
  · exact (deletion).site.first.serial.1

/-- The same unique-port exclusion for the second lower edge. -/
theorem retainedPort_edge_ne_second_lower
    (port : RetainedODeletionPort (deletion).site) :
    source.incidence.portEdge port.1 ≠ (deletion).site.second.lower := by
  apply input.retainedPort_edge_ne_free_edge_at_site port
    (deletion).site.second.lower
  · rw [input.deletionResult_site]
    exact input.site_second_lower_is_free
  · exact (deletion).site.second.serial.1

/-- A retained port's literal incident edge belongs to the upper-
representative carrier, including a remote port of a removed upper bond. -/
def retainedPortUpperRepresentativeEdge
    (port : RetainedODeletionPort (deletion).site) :
    (deletion).UpperRepresentativeEdge :=
  ⟨source.incidence.portEdge port.1,
    input.retainedPort_edge_ne_first_lower port,
    input.retainedPort_edge_ne_second_lower port⟩

@[simp]
theorem retainedPortUpperRepresentativeEdge_val
    (port : RetainedODeletionPort (deletion).site) :
    (input.retainedPortUpperRepresentativeEdge port).1 =
      source.incidence.portEdge port.1 := rfl

/-- Every retained source port reads exactly its original source phase in
the transported target tuple. Remote upper-bond ports read the new bottom
replacement and keep the original upper phase, as required by (7.14). -/
theorem upperRepresentativePhaseTransport_retainedPort {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (port : RetainedODeletionPort (deletion).site) :
    (deletion).upperRepresentativePhaseTransport phases
        ((target).incidence.portEdge ((deletion).portEquiv port)) =
      phases (source.incidence.portEdge port.1) := by
  rw [(deletion).portEdge_map port]
  exact (deletion).upperRepresentativePhaseTransport_apply_edgeMap phases
    (input.retainedPortUpperRepresentativeEdge port)

/-- Target-indexed form: every actual target port reads the phase at its
unique retained source-port preimage. -/
theorem upperRepresentativePhaseTransport_targetPort {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (port : (target).incidence.Port) :
    (deletion).upperRepresentativePhaseTransport phases
        ((target).incidence.portEdge port) =
      phases (source.incidence.portEdge ((deletion).portEquiv.symm port).1) := by
  have hread := input.upperRepresentativePhaseTransport_retainedPort phases
    ((deletion).portEquiv.symm port)
  simpa only [Equiv.apply_symm_apply] using hread

/-- The ordered incoming pair of any target presentation, read at the exact
retained source preimages of its two bottom ports. -/
theorem upperRepresentativePhaseTransport_incomingPhasePair {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    presentation.incomingPhasePair
        ((deletion).upperRepresentativePhaseTransport phases) =
      (phases (source.incidence.portEdge
          ((deletion).portEquiv.symm presentation.bottomFirst).1),
        phases (source.incidence.portEdge
          ((deletion).portEquiv.symm presentation.bottomSecond).1)) := by
  apply Prod.ext
  · exact input.upperRepresentativePhaseTransport_targetPort phases
      presentation.bottomFirst
  · exact input.upperRepresentativePhaseTransport_targetPort phases
      presentation.bottomSecond

/-- The corresponding ordered outgoing pair uses the retained source
preimages of the target's literal two top ports. -/
theorem upperRepresentativePhaseTransport_outgoingPhasePair {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    presentation.outgoingPhasePair
        ((deletion).upperRepresentativePhaseTransport phases) =
      (phases (source.incidence.portEdge
          ((deletion).portEquiv.symm presentation.topFirst).1),
        phases (source.incidence.portEdge
          ((deletion).portEquiv.symm presentation.topSecond).1)) := by
  apply Prod.ext
  · exact input.upperRepresentativePhaseTransport_targetPort phases
      presentation.topFirst
  · exact input.upperRepresentativePhaseTransport_targetPort phases
      presentation.topSecond

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
