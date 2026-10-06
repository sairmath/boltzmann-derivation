module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualIsolatedUp
public import Boltzmann.Molecule.Definition812GeneralCutPhaseReader

/-!
# Literal original incidence and phase on a zero-boundary cut

An isolated subset contains every original segment which meets it. Thus
no maximal original class is affected by its removal. The actual whole-cut
edge carrier is exactly the untouched original carrier, including inherited
ends, and its physical phase reader retains every original port phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.AffectedSegmentPorts OvSegment.GeneralCutRaw
open OvSegment.GeneralCutLinePath OvSegment.GeneralCutPhaseReader

/-- A zero whole-state boundary cannot split any maximal original segment. -/
theorem p1218_stageFour_isolated_no_affected_class
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (edgeClass : M.MaximalOvSegment) :
    ¬ OriginalClassAffected hpath Aᶜ edgeClass := by
  classical
  intro affected
  obtain ⟨a, onA, selected⟩ := affected.1
  obtain ⟨b, onB, unselected⟩ := affected.2
  have member : b ∈ A := by simpa using unselected
  have intact := p1218_stageFour_isolated_segmentIntact hpath Finset.univ A
    (Finset.subset_univ A) (p1218_stageFour_empty_boundary_isolated M hbond A boundary)
    (fun _ _ => Finset.mem_univ _) member onB
  exact (Finset.mem_compl.mp selected) (intact onA)

/-- The actual whole-cut edge naming restricts to an equivalence from the
literal original edges when the removed subset has empty boundary. -/
noncomputable def p1218_stageFour_isolated_edge_equiv
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    M.Edge ≃ (generalCutIncidence hpath hacyclic Aᶜ).Edge := by
  classical
  let untouched (edge : M.Edge) : UntouchedOriginalEdge hpath Aᶜ :=
    ⟨edge, fun affected => p1218_stageFour_isolated_no_affected_class
      hpath hbond A boundary _ affected.2⟩
  apply Equiv.ofBijective (fun edge => generalCutEdgeNaming hpath hacyclic Aᶜ (Sum.inl (untouched edge)))
  constructor
  · intro a b same
    exact congrArg Subtype.val (Sum.inl.inj ((generalCutEdgeNaming hpath hacyclic Aᶜ).injective same))
  · intro edge
    obtain ⟨original | ⟨edgeClass, localEdge⟩, named⟩ :=
      (generalCutEdgeNaming hpath hacyclic Aᶜ).surjective edge
    · exact ⟨original.val, named⟩
    · exact (p1218_stageFour_isolated_no_affected_class hpath hbond A boundary
        edgeClass.val edgeClass.property).elim

/-- Every port retains its literal original edge under the actual naming. -/
theorem p1218_stageFour_isolated_edge_equiv_port
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (port : M.Port) :
    p1218_stageFour_isolated_edge_equiv hpath hacyclic hbond A boundary (M.portEdge port) =
      (generalCutIncidence hpath hacyclic Aᶜ).portEdge port := by
  exact (generalCutRaw_portEdge_untouched hpath hacyclic Aᶜ port
    (fun affected => p1218_stageFour_isolated_no_affected_class
      hpath hbond A boundary _ affected.2)).symm

/-- No bond or end changes form on an isolated whole cut. -/
theorem p1218_stageFour_isolated_edge_equiv_form
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (edge : M.Edge) :
    (generalCutIncidence hpath hacyclic Aᶜ).edgeForm
      (p1218_stageFour_isolated_edge_equiv hpath hacyclic hbond A boundary edge) =
        M.edgeForm edge := by
  exact generalCutRaw_untouched_edgeForm hpath hacyclic Aᶜ
    ⟨edge, fun affected => p1218_stageFour_isolated_no_affected_class
      hpath hbond A boundary _ affected.2⟩

/-- The existing physical whole-cut phase reader retains each literal
original port phase, without a phase diagonal hypothesis for isolated cuts. -/
theorem p1218_stageFour_isolated_phase_reader_port
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d M) (port : M.Port) :
    generalCutPhaseReader hpath hacyclic Aᶜ d source
      ((generalCutIncidence hpath hacyclic Aᶜ).portEdge port) = source (M.portEdge port) := by
  apply generalCutPhaseReader_port
  intro edgeClass
  exact (p1218_stageFour_isolated_no_affected_class hpath hbond A boundary
    edgeClass.val edgeClass.property).elim

/-- Every actual whole-cut edge, including atom-free inherited ends, reads
its literal original phase through the same proved edge equivalence. -/
theorem p1218_stageFour_isolated_phase_reader_edge
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d M) (edge : M.Edge) :
    generalCutPhaseReader hpath hacyclic Aᶜ d source
      (p1218_stageFour_isolated_edge_equiv hpath hacyclic hbond A boundary edge) =
        source edge := by
  exact generalCutPhaseReader_named_untouched hpath hacyclic Aᶜ d source
    ⟨edge, fun affected => p1218_stageFour_isolated_no_affected_class
      hpath hbond A boundary _ affected.2⟩

end Boltzmann.Molecule.RawIncidence
