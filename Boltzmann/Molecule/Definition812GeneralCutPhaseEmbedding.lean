module

public import Boltzmann.Molecule.Definition812GeneralCutPhaseReader

/-!
# Exact source recovery and image of the actual general-cut phase reader

Every original star edge has its own actual cut star edge through the
proved carrier equivalence. Every original fixed end has its separate
inherited fixed-edge summand. These are the coordinates used to recover
ALL original phases, including supplied fixed parameters and empty edges.
No affected-bond diagonal, contact condition, or portwise phase equality
is required for this left inverse.

The whole-cut image is exactly the set of assignments whose new fixed
copies equal their same-class actual nonfixed anchor coordinate. There
are no constraints on inherited fixed parameters. Both phase maps are
continuous and measurable. This gives source recovery for arbitrary
tests, not equality of source/cut measures or of singular operators.
The endpoint-complete implemented anchor is retained unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutPhaseEmbedding

open Classical MeasureTheory
open AffectedSegmentPorts GeneralCutLinePath GeneralCutStarData GeneralCutFixedData
open GeneralCutAnchors GeneralCutPhaseReader

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
  (selection : Finset M.Atom)

local notation "Cut" => generalCutIncidence hpath hacyclic selection

/-- Select the actual retained cut coordinate of an original edge. Star
edges use their inverse label equivalence; original fixed ends use only
the inherited summand, never a newly created fixed-copy coordinate. -/
def originalEdgeInCut (edge : M.Edge) : (Cut).Edge :=
  if star : edge ∈ M.starEdges then
    ((generalCutStarEdgeEquiv hpath hacyclic selection).symm ⟨edge, star⟩).val
  else
    ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm
      (Sum.inl ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩)).val

theorem originalEdgeInCut_star (edge : Definition73StarEdge M) :
    originalEdgeInCut hpath hacyclic selection edge.val =
      ((generalCutStarEdgeEquiv hpath hacyclic selection).symm edge).val := by
  simp only [originalEdgeInCut, dite_eq_left edge.property]

theorem originalEdgeInCut_fixed (edge : Definition73FixedEdge M) :
    originalEdgeInCut hpath hacyclic selection edge.val =
      ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm (Sum.inl edge)).val := by
  have notStar := (M.not_mem_starEdges_iff_mem_fixedEndEdges edge.val).mpr edge.property
  simp only [originalEdgeInCut, dite_eq_right notStar]

/-- Recover every original raw edge from its exact retained coordinate. -/
def recoverOriginalPhases (d : ℕ)
    (target : Definition73AllEdgePhaseConfiguration d Cut) :
    Definition73AllEdgePhaseConfiguration d M :=
  fun edge => target (originalEdgeInCut hpath hacyclic selection edge)

/-- The genuine recovery map is continuous, including empty carriers. -/
theorem continuous_recoverOriginalPhases (d : ℕ) :
    Continuous (recoverOriginalPhases hpath hacyclic selection d) :=
  continuous_pi fun edge => continuous_apply (originalEdgeInCut hpath hacyclic selection edge)

theorem measurable_recoverOriginalPhases (d : ℕ) :
    Measurable (recoverOriginalPhases hpath hacyclic selection d) :=
  Measurable.of_eval fun edge =>
    measurable_pi_apply (originalEdgeInCut hpath hacyclic selection edge)

/-- Exact recovery on original star coordinates. -/
theorem recoverOriginalPhases_star (d : ℕ)
    (target : Definition73AllEdgePhaseConfiguration d Cut)
    (edge : Definition73StarEdge M) :
    recoverOriginalPhases hpath hacyclic selection d target edge.val =
      target ((generalCutStarEdgeEquiv hpath hacyclic selection).symm edge).val := by
  unfold recoverOriginalPhases
  rw [originalEdgeInCut_star]

/-- Exact recovery of the independently supplied inherited fixed block. -/
theorem recoverOriginalPhases_fixed (d : ℕ)
    (target : Definition73AllEdgePhaseConfiguration d Cut)
    (edge : Definition73FixedEdge M) :
    recoverOriginalPhases hpath hacyclic selection d target edge.val =
      target ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm (Sum.inl edge)).val := by
  unfold recoverOriginalPhases
  rw [originalEdgeInCut_fixed]

/-- The source reader really has this left inverse on ALL original phase
assignments. No source diagonal or extra alignment premise is used. -/
theorem recoverOriginalPhases_reader (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d M) :
    recoverOriginalPhases hpath hacyclic selection d
      (generalCutPhaseReader hpath hacyclic selection d source) = source := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · let original : Definition73StarEdge M := ⟨edge, star⟩
    change recoverOriginalPhases hpath hacyclic selection d _ original.val = _
    rw [recoverOriginalPhases_star, generalCutPhaseReader_star, Equiv.apply_symm_apply]
  · let original : Definition73FixedEdge M :=
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
    change recoverOriginalPhases hpath hacyclic selection d _ original.val = _
    rw [recoverOriginalPhases_fixed, generalCutPhaseReader_inherited_fixed]

/-- Injectivity is a consequence of explicit source recovery, not an input. -/
theorem injective_generalCutPhaseReader (d : ℕ) :
    Function.Injective (generalCutPhaseReader hpath hacyclic selection d) := by
  intro first second same
  have recovered := congrArg (recoverOriginalPhases hpath hacyclic selection d) same
  simpa only [recoverOriginalPhases_reader] using recovered

/-- Every actual target phase is one literal original coordinate: its
star label, its inherited fixed edge, or its proved original anchor bond. -/
def generalCutPhaseLabel (edge : (Cut).Edge) : M.Edge :=
  if star : edge ∈ (Cut).starEdges then
    (generalCutStarEdgeEquiv hpath hacyclic selection ⟨edge, star⟩).val
  else
    match generalCutFixedEdgeEquiv hpath hacyclic selection
      ⟨edge, ((Cut).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩ with
    | Sum.inl original => original.val
    | Sum.inr block => (affectedAnchorBond hpath hacyclic selection block.1).val.val

/-- This label description is proved from the existing actual reader. -/
theorem generalCutPhaseReader_eq_label (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d M) (edge : (Cut).Edge) :
    generalCutPhaseReader hpath hacyclic selection d source edge =
      source (generalCutPhaseLabel hpath hacyclic selection edge) := by
  unfold generalCutPhaseLabel
  split_ifs with star
  · exact generalCutPhaseReader_star hpath hacyclic selection d source ⟨edge, star⟩
  · let fixed : Definition73FixedEdge Cut :=
      ⟨edge, ((Cut).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
    change generalCutPhaseReader hpath hacyclic selection d source fixed.val = _
    rw [generalCutPhaseReader_fixed]
    cases generalCutFixedEdgeEquiv hpath hacyclic selection fixed <;> rfl

theorem continuous_generalCutPhaseReader (d : ℕ) :
    Continuous (generalCutPhaseReader hpath hacyclic selection d) := by
  apply continuous_pi
  intro edge
  simp_rw [generalCutPhaseReader_eq_label]
  exact continuous_apply _

theorem measurable_generalCutPhaseReader (d : ℕ) :
    Measurable (generalCutPhaseReader hpath hacyclic selection d) := by
  apply Measurable.of_eval
  intro edge
  simp_rw [generalCutPhaseReader_eq_label]
  exact measurable_pi_apply _

/-- The actual original anchor is a star edge because it is a proved
original bond. Its cut coordinate is determined by the carrier inverse. -/
def originalAnchorStar (edgeClass : AffectedOriginalClass hpath selection) :
    Definition73StarEdge M :=
  ⟨(affectedAnchorBond hpath hacyclic selection edgeClass).val.val,
    (M.mem_starEdges _).mpr
      (Or.inl (affectedAnchorBond hpath hacyclic selection edgeClass).val.property)⟩

/-- The exact image constraints only affect NEW fixed copies. Original
fixed parameters remain arbitrary and are recovered independently. -/
def NewFixedCopiesAgree (d : ℕ)
    (target : Definition73AllEdgePhaseConfiguration d Cut) : Prop :=
  ∀ edgeClass : AffectedOriginalClass hpath selection,
    ∀ copy : AffectedFixedCopy hpath hacyclic selection edgeClass,
      target ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm
        (Sum.inr ⟨edgeClass, copy⟩)).val =
      target ((generalCutStarEdgeEquiv hpath hacyclic selection).symm
        (originalAnchorStar hpath hacyclic selection edgeClass)).val

/-- Every actual reader output satisfies the same-class new-copy equations. -/
theorem newFixedCopiesAgree_reader (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d M) :
    NewFixedCopiesAgree hpath hacyclic selection d
      (generalCutPhaseReader hpath hacyclic selection d source) := by
  intro edgeClass copy
  rw [generalCutPhaseReader_fixed, Equiv.apply_symm_apply,
    generalCutPhaseReader_star, Equiv.apply_symm_apply]
  rfl

/-- Conversely, those actual new-copy equations suffice to reconstruct
the whole assignment. Stars and inherited fixed ends already cancel. -/
theorem generalCutPhaseReader_recover_of_agree (d : ℕ)
    (target : Definition73AllEdgePhaseConfiguration d Cut)
    (agree : NewFixedCopiesAgree hpath hacyclic selection d target) :
    generalCutPhaseReader hpath hacyclic selection d
      (recoverOriginalPhases hpath hacyclic selection d target) = target := by
  funext edge
  by_cases star : edge ∈ (Cut).starEdges
  · let cutStar : Definition73StarEdge Cut := ⟨edge, star⟩
    change generalCutPhaseReader hpath hacyclic selection d _ cutStar.val = _
    rw [generalCutPhaseReader_star, recoverOriginalPhases_star, Equiv.symm_apply_apply]
  · let cutFixed : Definition73FixedEdge Cut :=
      ⟨edge, ((Cut).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
    change generalCutPhaseReader hpath hacyclic selection d _ cutFixed.val = target cutFixed.val
    obtain ⟨block, blockEq⟩ := (generalCutFixedEdgeEquiv hpath hacyclic selection).symm.surjective cutFixed
    rw [← blockEq, generalCutPhaseReader_fixed, Equiv.apply_symm_apply]
    cases block with
    | inl original =>
        change recoverOriginalPhases hpath hacyclic selection d target original.val = _
        exact recoverOriginalPhases_fixed hpath hacyclic selection d target original
    | inr block =>
        change recoverOriginalPhases hpath hacyclic selection d target
          (originalAnchorStar hpath hacyclic selection block.1).val = _
        rw [recoverOriginalPhases_star]
        exact (agree block.1 block.2).symm

/-- A complete image characterization on the actual whole-cut phase
carrier, without requiring positivity, regularity, fullness, or contact. -/
theorem mem_range_generalCutPhaseReader_iff (d : ℕ)
    (target : Definition73AllEdgePhaseConfiguration d Cut) :
    target ∈ Set.range (generalCutPhaseReader hpath hacyclic selection d) ↔
      NewFixedCopiesAgree hpath hacyclic selection d target := by
  constructor
  · rintro ⟨source, rfl⟩
    exact newFixedCopiesAgree_reader hpath hacyclic selection d source
  · intro agree
    exact ⟨recoverOriginalPhases hpath hacyclic selection d target,
      generalCutPhaseReader_recover_of_agree hpath hacyclic selection d target agree⟩

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutPhaseEmbedding
