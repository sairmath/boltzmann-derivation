module

public import Boltzmann.Molecule.Definition73AllODeletionLiteralCoordinates

/-!
# Actual all-O transport of the whole initial-link relation

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11 and 3.22,
printed pages 28--29 and 32--33; Definition 7.3, equations (7.5)--(7.8),
and Definition 8.10 with Proposition 8.13, printed pages 64--73.
The maps and terminal input are constructed from the ACTUAL complete
O-deletion sequence, not from per-step compatibility or integral hypotheses.
Original bottom ends, links, normalized particles, layer values, minus
shifts and the integer epsilon factor are retained. Target fullness and
regularity follow from source data; target choices are not aligned by fiat.
This remains the regular-only all-bottom theory, not unrestricted Delta,
arbitrary fixed-end operators, physical acceptance or full Proposition 8.13.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory
open scoped BigOperators

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- Every original link keeps its actual physical separation under the
genuine link, bottom-end, line and particle-count maps. -/
theorem initialLinkDistance_definition73PhysicalConfigurationMeasurableEquiv
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (z : Boltzmann.Configuration d source.incidence.lineCount)
    (link : source.incidence.Link) :
    initialLinkDistance deletion.target_wellFormed
        (deletion.transportNormalizedLineLabeling labels)
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d z)
        (deletion.linkEquiv link) =
      initialLinkDistance deletion.source_wellFormed labels z link := by
  obtain ⟨⟨first, second⟩, ends⟩ := Sym2.mk_surjective (source.links.linkEnds link)
  change Sym2.mk first second = source.links.linkEnds link at ends
  have targetEnds := deletion.linkEnds_map link
  rw [← ends, Sym2.map_mk] at targetEnds
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk deletion.target_wellFormed _ _ _
      (deletion.bottomEndEquiv first) (deletion.bottomEndEquiv second) targetEnds,
    initialLinkDistance_eq_of_linkEnds_eq_mk deletion.source_wellFormed labels z link
      first second ends.symm,
    deletion.bottomEndEquiv_lineOfEdge, deletion.bottomEndEquiv_lineOfEdge,
    deletion.transportNormalizedLineLabeling_apply,
    deletion.transportNormalizedLineLabeling_apply,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply]

/-- The entire printed relation transports in both directions. Individual
link contributions, including either allowed boundary value, are retained. -/
theorem initialLinkFactorRelation_definition73PhysicalConfigurationMeasurableEquiv_iff
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (z : Boltzmann.Configuration d source.incidence.lineCount) (value : ℝ) :
    InitialLinkFactorRelation deletion.target_wellFormed
        (deletion.transportNormalizedLineLabeling labels) epsilon
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d z) value ↔
      InitialLinkFactorRelation deletion.source_wellFormed labels epsilon z value := by
  have single (link : source.incidence.Link) (contribution : ℝ) :
      InitialLinkSingleFactorRelation deletion.target_wellFormed
          (deletion.transportNormalizedLineLabeling labels) epsilon
          (deletion.definition73PhysicalConfigurationMeasurableEquiv d z)
          (deletion.linkEquiv link) contribution ↔
        InitialLinkSingleFactorRelation deletion.source_wellFormed labels epsilon z link contribution := by
    unfold InitialLinkSingleFactorRelation
    rw [deletion.initialLinkDistance_definition73PhysicalConfigurationMeasurableEquiv labels z link]
  constructor
  · rintro ⟨contribution, permitted, product⟩
    refine ⟨contribution ∘ deletion.linkEquiv,
      fun link => (single link _).mp (permitted (deletion.linkEquiv link)), ?_⟩
    rw [product]
    simpa only [RawIncidence.linkFinset, Function.comp_apply] using
      (deletion.linkEquiv.prod_comp contribution).symm
  · rintro ⟨contribution, permitted, product⟩
    refine ⟨contribution ∘ deletion.linkEquiv.symm, ?_, ?_⟩
    · intro link
      obtain ⟨original, rfl⟩ := deletion.linkEquiv.surjective link
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        (single original _).mpr (permitted original)
    · rw [product]
      simpa only [RawIncidence.linkFinset, Function.comp_apply] using
        (deletion.linkEquiv.symm.prod_comp contribution).symm

/-- Construct the actual target admissible initial-link factor by pullback
of the original value function, without selecting a new equality convention. -/
def definition73TransportAdmissibleInitialLinkFactor
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon) :
    AdmissibleInitialLinkFactor (d := d) deletion.target_wellFormed
      (deletion.transportNormalizedLineLabeling labels) epsilon where
  value := factor.value ∘ (deletion.definition73PhysicalConfigurationMeasurableEquiv d).symm
  satisfies z := by
    have transported :=
      (deletion.initialLinkFactorRelation_definition73PhysicalConfigurationMeasurableEquiv_iff
        labels epsilon ((deletion.definition73PhysicalConfigurationMeasurableEquiv d).symm z)
        (factor.value ((deletion.definition73PhysicalConfigurationMeasurableEquiv d).symm z))).mpr
        (factor.satisfies _)
    simpa only [MeasurableEquiv.apply_symm_apply, Function.comp_apply] using transported
  measurable_value := factor.measurable_value.comp
    (deletion.definition73PhysicalConfigurationMeasurableEquiv d).symm.measurable

/-- The constructed factor keeps the exact original value on the same
physical configuration, not merely an almost-everywhere branch agreement. -/
theorem definition73TransportAdmissibleInitialLinkFactor_value
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon)
    (z : Boltzmann.Configuration d source.incidence.lineCount) :
    (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor).value
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d z) = factor.value z := by
  exact congrArg factor.value
    ((deletion.definition73PhysicalConfigurationMeasurableEquiv d).symm_apply_apply z)

end

end Boltzmann.Molecule.AllODeletion
