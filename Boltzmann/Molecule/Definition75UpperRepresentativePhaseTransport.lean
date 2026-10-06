module

public import Boltzmann.Molecule.OSurgery
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Proposition 7.5: upper representatives for the reduced phase boundary

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the outgoing boundary in (7.14).

This module chooses the upper edge of each spliced serial pair
as the target-edge representative. The certified deletion's edge map itself
identifies both lower and upper source edges, so it is not a bijection on
the full source carrier. Excluding exactly the two lower edges makes it a
literal bijection and sends upper source phases to the new target boundary.

The bridge is valid for every certified O-deletion, without a new fullness
premise. It does not identify a C-deletion with an O-deletion of the original
source, nor transport collision kernels, physical indicators or the integral
identities (7.13)--(7.16).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

namespace ODeletion

variable {source target : MoleculeData} (deletion : ODeletion source target)

/-- Source edges after forgetting exactly the two incoming representatives.
The two outgoing representatives are retained. -/
abbrev UpperRepresentativeEdge :=
  {edge : source.incidence.Edge //
    edge ≠ deletion.site.first.lower ∧ edge ≠ deletion.site.second.lower}

/-- The first outgoing edge is a retained upper representative. -/
def firstUpperRepresentativeEdge : deletion.UpperRepresentativeEdge :=
  ⟨deletion.site.first.upper,
    deletion.site.first_lower_ne_first_upper.symm,
    deletion.site.first_upper_ne_second_lower⟩

/-- The second outgoing edge is a retained upper representative. -/
def secondUpperRepresentativeEdge : deletion.UpperRepresentativeEdge :=
  ⟨deletion.site.second.upper,
    deletion.site.first_lower_ne_second_upper.symm,
    deletion.site.second_lower_ne_second_upper.symm⟩

@[simp] theorem firstUpperRepresentativeEdge_val :
    deletion.firstUpperRepresentativeEdge.1 = deletion.site.first.upper :=
  rfl

@[simp] theorem secondUpperRepresentativeEdge_val :
    deletion.secondUpperRepresentativeEdge.1 = deletion.site.second.upper :=
  rfl

/-- The deletion map is injective after removing the two lower identities. -/
theorem edgeMap_upperRepresentative_injective :
    Function.Injective (fun edge : deletion.UpperRepresentativeEdge ↦
      deletion.edgeMap edge.1) := by
  intro first second heq
  apply Subtype.ext
  rcases (deletion.edgeMap_eq_iff first.1 second.1).mp heq with
    heq | ⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩
  · exact heq
  · simp only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] at hfirst hsecond
    exact (hfirst.resolve_left first.2.1).trans
      (hsecond.resolve_left second.2.1).symm
  · simp only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] at hfirst hsecond
    exact (hfirst.resolve_left first.2.2).trans
      (hsecond.resolve_left second.2.2).symm

/-- Every target edge has a representative other than the two lower edges;
each excluded lower edge is replaced by its literal serial upper edge. -/
theorem edgeMap_upperRepresentative_surjective :
    Function.Surjective (fun edge : deletion.UpperRepresentativeEdge ↦
      deletion.edgeMap edge.1) := by
  intro targetEdge
  obtain ⟨edge, hedge⟩ := deletion.edgeMap_surjective targetEdge
  by_cases hfirst : edge = deletion.site.first.lower
  · refine ⟨deletion.firstUpperRepresentativeEdge, ?_⟩
    change deletion.edgeMap deletion.site.first.upper = targetEdge
    rw [deletion.edgeMap_first_upper]
    simpa only [hfirst, deletion.edgeMap_first_lower] using hedge
  · by_cases hsecond : edge = deletion.site.second.lower
    · refine ⟨deletion.secondUpperRepresentativeEdge, ?_⟩
      change deletion.edgeMap deletion.site.second.upper = targetEdge
      rw [deletion.edgeMap_second_upper]
      simpa only [hsecond, deletion.edgeMap_second_lower] using hedge
    · exact ⟨⟨edge, hfirst, hsecond⟩, hedge⟩

/-- Exact target-edge identities represented by all source edges except the
two lower ones. This is a restriction of the actual certified edge map. -/
def upperRepresentativeEdgeEquiv :
    deletion.UpperRepresentativeEdge ≃ target.incidence.Edge :=
  Equiv.ofBijective (fun edge ↦ deletion.edgeMap edge.1)
    ⟨deletion.edgeMap_upperRepresentative_injective,
      deletion.edgeMap_upperRepresentative_surjective⟩

@[simp] theorem upperRepresentativeEdgeEquiv_apply
    (edge : deletion.UpperRepresentativeEdge) :
    deletion.upperRepresentativeEdgeEquiv edge = deletion.edgeMap edge.1 :=
  rfl

@[simp] theorem upperRepresentativeEdgeEquiv_first :
    deletion.upperRepresentativeEdgeEquiv deletion.firstUpperRepresentativeEdge =
      deletion.firstReplacement :=
  deletion.edgeMap_first_upper

@[simp] theorem upperRepresentativeEdgeEquiv_second :
    deletion.upperRepresentativeEdgeEquiv deletion.secondUpperRepresentativeEdge =
      deletion.secondReplacement :=
  deletion.edgeMap_second_upper

/-- The first target replacement reads the original upper, not lower, edge. -/
@[simp] theorem upperRepresentativeEdgeEquiv_symm_first_val :
    (deletion.upperRepresentativeEdgeEquiv.symm deletion.firstReplacement).1 =
      deletion.site.first.upper := by
  rw [← deletion.upperRepresentativeEdgeEquiv_first, Equiv.symm_apply_apply]
  rfl

/-- The second target replacement reads the original upper edge. -/
@[simp] theorem upperRepresentativeEdgeEquiv_symm_second_val :
    (deletion.upperRepresentativeEdgeEquiv.symm deletion.secondReplacement).1 =
      deletion.site.second.upper := by
  rw [← deletion.upperRepresentativeEdgeEquiv_second, Equiv.symm_apply_apply]
  rfl

/-- Phase tuples on the upper-representative source carrier are exactly the
all-edge phase tuples of the target. -/
def upperRepresentativePhaseMeasurableEquiv (d : ℕ) :
    (deletion.UpperRepresentativeEdge → Boltzmann.PhasePoint d) ≃ᵐ
      Definition73AllEdgePhaseConfiguration d target.incidence :=
  MeasurableEquiv.piCongrLeft (fun _ : target.incidence.Edge ↦
    Boltzmann.PhasePoint d) deletion.upperRepresentativeEdgeEquiv

@[simp] theorem upperRepresentativePhaseMeasurableEquiv_apply_edgeMap
    (d : ℕ) (phases : deletion.UpperRepresentativeEdge → Boltzmann.PhasePoint d)
    (edge : deletion.UpperRepresentativeEdge) :
    deletion.upperRepresentativePhaseMeasurableEquiv d phases
        (deletion.edgeMap edge.1) = phases edge :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.Edge ↦ Boltzmann.PhasePoint d)
    deletion.upperRepresentativeEdgeEquiv phases edge

/-- The outgoing-representative chart preserves literal finite-product phase
Lebesgue volume in every dimension, with no scalar factor. -/
theorem measurePreserving_upperRepresentativePhaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (deletion.upperRepresentativePhaseMeasurableEquiv d)
      (volume : Measure (deletion.UpperRepresentativeEdge → Boltzmann.PhasePoint d))
      (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : target.incidence.Edge ↦ Boltzmann.PhasePoint d)
    deletion.upperRepresentativeEdgeEquiv

/-- The target phase assignment formed from the actual original upper
representatives. It deliberately ignores only the two source lower phases. -/
def upperRepresentativePhaseTransport {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence) :
    Definition73AllEdgePhaseConfiguration d target.incidence :=
  deletion.upperRepresentativePhaseMeasurableEquiv d (fun edge ↦ phases edge.1)

@[simp] theorem upperRepresentativePhaseTransport_apply_edgeMap {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (edge : deletion.UpperRepresentativeEdge) :
    deletion.upperRepresentativePhaseTransport phases (deletion.edgeMap edge.1) =
      phases edge.1 :=
  deletion.upperRepresentativePhaseMeasurableEquiv_apply_edgeMap d
    (fun edge ↦ phases edge.1) edge

@[simp] theorem upperRepresentativePhaseTransport_firstReplacement {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence) :
    deletion.upperRepresentativePhaseTransport phases deletion.firstReplacement =
      phases deletion.site.first.upper := by
  rw [← deletion.edgeMap_first_upper]
  exact deletion.upperRepresentativePhaseTransport_apply_edgeMap phases
    deletion.firstUpperRepresentativeEdge

@[simp] theorem upperRepresentativePhaseTransport_secondReplacement {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence) :
    deletion.upperRepresentativePhaseTransport phases deletion.secondReplacement =
      phases deletion.site.second.upper := by
  rw [← deletion.edgeMap_second_upper]
  exact deletion.upperRepresentativePhaseTransport_apply_edgeMap phases
    deletion.secondUpperRepresentativeEdge

/-- Every retained source edge is read at its exact certified target image. -/
@[simp] theorem upperRepresentativePhaseTransport_retained {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (edge : RetainedODeletionEdge deletion.site) :
    deletion.upperRepresentativePhaseTransport phases (deletion.edgeMap edge.1) =
      phases edge.1 := by
  apply deletion.upperRepresentativePhaseTransport_apply_edgeMap phases
    ⟨edge.1, ?_, ?_⟩
  · intro heq
    exact edge.2 (heq.symm ▸ deletion.site.first_lower_mem)
  · intro heq
    exact edge.2 (heq.symm ▸ deletion.site.second_lower_mem)

/-- Forming the target tuple from outgoing representatives is measurable. -/
theorem measurable_upperRepresentativePhaseTransport (d : ℕ) :
    Measurable (deletion.upperRepresentativePhaseTransport (d := d)) := by
  apply (deletion.upperRepresentativePhaseMeasurableEquiv d).measurable.comp
  exact measurable_pi_lambda _ (fun edge ↦ measurable_pi_apply edge.1)

end ODeletion

end

end Boltzmann.Molecule
