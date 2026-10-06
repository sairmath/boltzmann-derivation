module

public import Boltzmann.Estimates.Section92InitialLinkCandidateData
public import Boltzmann.Molecule.InitialGainRepresentative

/-!
# Regular exact-F eligibility of the original 10.1 candidate source

Keep the original raw incidence, layers, labels, and selected gains. The
new actual link data has the same supported lines and remains a forest.
Hence all exact regular-F clauses, including gain-or-link bottom descent,
are preserved. This is static eligibility, not a transfer of collision
measures to a different epsilon or a whole-Q integral rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92NormalizedRegularQualification

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10
open Section92InitialLinkCandidateData

noncomputable section

/-- The actual decorated candidate source, with the original singleton gains. -/
def normalizedSource (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) : InitialGainMolecule :=
  ⟨molecule original.molecule lowest forest candidate,
    gain original.molecule lowest forest candidate original.gain⟩

private theorem lineHasLink_iff_label (M : LabeledMolecule) (line : M.data.incidence.Line) :
    M.data.LineHasInitialLink M.wellFormed line ↔ M.labels line ∈ initialLinkLabelSet M := by
  constructor
  · intro linked
    exact (mem_initialLinkLabelSet M _).mpr ⟨line, linked, rfl⟩
  · intro member
    obtain ⟨other, linked, same⟩ := (mem_initialLinkLabelSet M _).mp member
    exact M.labels.injective same ▸ linked

/-- Initial support is the same literal predicate on every original line. -/
theorem lineHasInitialSupport_iff_original
    (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) (line : original.molecule.data.incidence.Line) :
    (normalizedSource original lowest forest candidate).gain.LineHasInitialSupport
      (normalizedSource original lowest forest candidate).molecule.wellFormed line ↔
      original.gain.LineHasInitialSupport original.molecule.wellFormed line := by
  unfold InitialGainSet.LineHasInitialSupport
  rw [lineHasLink_iff_label, lineHasLink_iff_label]
  change (original.molecule.labels line ∈
      initialLinkLabelSet (molecule original.molecule lowest forest candidate) ∨
      original.gain.LineHasGain original.molecule.wellFormed line) ↔ _
  rw [initialLinkLabelSet_eq_original]

/-- Regular exact-F membership survives this actual same-incidence relinking.
The bottom descent is transported by the proved support identity. -/
theorem exactIsFRepresentative
    (original : InitialGainMolecule)
    (parameters : MoleculeData.Definition320Parameters)
    (member : original.ExactIsFRepresentative parameters)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (normalizedSource original lowest forest candidate).ExactIsFRepresentative parameters := by
  obtain ⟨_originalLowest, highest, lifespan, sizes, clusterBounds, forests, descent⟩ := member
  refine ⟨lowest, highest, lifespan, sizes, clusterBounds,
    ⟨forests.1, bottomInitialLinkGraphIsForest original.molecule lowest forest candidate⟩, ?_⟩
  change ∀ layer : AtomLayer original.molecule.data.layers.bounds,
    (normalizedSource original lowest forest candidate).gain.Definition320ClauseDAt
      (normalizedSource original lowest forest candidate).molecule.wellFormed layer
  intro layer
  have originalDescent := descent layer
  unfold InitialGainSet.Definition320ClauseDAt at originalDescent ⊢
  change (if layer = original.molecule.data.layers.bounds.bottom then
    (normalizedSource original lowest forest candidate).gain.Definition320ClauseDBottom
      (normalizedSource original lowest forest candidate).molecule.wellFormed
    else ∃ previous : AtomLayer original.molecule.data.layers.bounds,
      original.molecule.data.Definition320ClauseDAbove layer previous)
  by_cases bottom : layer = original.molecule.data.layers.bounds.bottom
  · rw [ite_eq_left bottom] at originalDescent ⊢
    unfold InitialGainSet.Definition320ClauseDBottom at originalDescent ⊢
    intro line crossing
    rcases originalDescent line crossing with another | connected | supported
    · exact Or.inl another
    · obtain ⟨other, hasSupport, path⟩ := connected
      exact Or.inr (Or.inl ⟨other,
        (lineHasInitialSupport_iff_original original lowest forest candidate other).mpr hasSupport, path⟩)
    · exact Or.inr (Or.inr
        ((lineHasInitialSupport_iff_original original lowest forest candidate line).mpr supported))
  · rw [ite_eq_right bottom] at originalDescent ⊢
    exact originalDescent

/-- The upper link degree is proved on the same qualified candidate source. -/
theorem qualified_atMostTwoLinksPerEnd
    (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (normalizedSource original lowest forest candidate).molecule.data.AtMostTwoLinksPerEnd :=
  atMostTwoLinksPerEnd original.molecule lowest forest candidate

/-- The genuine 10.1 producer chooses an actually qualified regular source
from the fixed finite candidate family, with the original complete weight. -/
theorem exists_qualified_regular_candidate_majorant
    (original : InitialGainMolecule)
    (parameters : MoleculeData.Definition320Parameters)
    (member : original.ExactIsFRepresentative parameters)
    (labels : NormalizedLineLabeling original.molecule.data.incidence)
    (oldBoundary : original.molecule.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Boltzmann.HardSphere.Equation571InitialVertex
      (initialLinkLabelSet original.molecule)) → InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet original.molecule).card)
    (z : Boltzmann.Configuration d original.molecule.data.incidence.lineCount) :
    let lowest := member.1
    let forest := member.2.2.2.2.2.1.2
    ∃ candidate : Candidate original.molecule,
      (normalizedSource original lowest forest candidate).ExactIsFRepresentative parameters ∧
      (normalizedSource original lowest forest candidate).molecule.data.AtMostTwoLinksPerEnd ∧
      original.gain.fullInitialFactor original.molecule.wellFormed labels oldBoundary epsilon z ≤
        InitialGainNormalization.factor original.molecule original.gain lowest labels
          newBoundary epsilon z candidate.1 := by
  intro lowest forest
  obtain ⟨candidate, majorant⟩ := exists_candidate_majorant original.molecule lowest forest
    original.gain labels oldBoundary newBoundary positive small supportSmall z
  exact ⟨candidate, exactIsFRepresentative original parameters member lowest forest candidate,
    qualified_atMostTwoLinksPerEnd original lowest forest candidate, majorant⟩

end

end Boltzmann.Estimates.Section92NormalizedRegularQualification
