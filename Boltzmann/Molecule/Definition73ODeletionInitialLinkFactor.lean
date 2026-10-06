module

public import Boltzmann.Molecule.Definition73ODeletionRegularJointDomination
public import Boltzmann.Molecule.Definition73LiteralRealInputHistory

/-!
# Exact initial-link factor transport under actual O-deletion

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11 and 3.22(2),
equation (3.9), printed pp. 28--29 and 32--33; literal equation (7.8)
on pp. 64--65 and the O-deletion comparison on p. 72.

The actual line-count equality gives the explicit physical-configuration
chart. Each original Link identity keeps its unordered physical endpoints
through the genuine bottom-end and line equivalences. Consequently every
physical link distance is unchanged, and the ENTIRE printed factor
relation transports in both directions by the same real contributions.

Both non-strict branches at separation equal to epsilon remain. The target
admissible factor is constructed by exact pullback of the original value
function, including any original boundary choices; no new convention,
AE boundary claim or target-factor alignment hypothesis is introduced.
Empty carriers, shared endpoints, all real epsilon and all dimensions
are retained. No regularity, fullness, physical trajectory or integral
comparison is asserted in this coordinate/factor module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical MeasureTheory
open scoped BigOperators

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The actual equality of particle counts gives the explicit physical
configuration chart, with no arbitrary permutation of particle identities. -/
def definition73PhysicalConfigurationMeasurableEquiv
    (deletion : ODeletion source target) (d : ℕ) :
    Boltzmann.Configuration d source.incidence.lineCount ≃ᵐ
      Boltzmann.Configuration d target.incidence.lineCount :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin target.incidence.lineCount =>
    Boltzmann.PhasePoint d) (finCongr deletion.lineCount_eq)

/-- The explicit finite-count cast changes no actual particle phase. -/
theorem definition73PhysicalConfigurationMeasurableEquiv_apply
    (deletion : ODeletion source target)
    (z : Boltzmann.Configuration d source.incidence.lineCount)
    (particle : Fin source.incidence.lineCount) :
    deletion.definition73PhysicalConfigurationMeasurableEquiv d z
        (finCongr deletion.lineCount_eq particle) = z particle :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin target.incidence.lineCount => Boltzmann.PhasePoint d)
    (finCongr deletion.lineCount_eq) z particle

/-- Every original link keeps its actual physical separation under the
genuine link, bottom-end, line and particle-count maps. -/
theorem initialLinkDistance_definition73PhysicalConfigurationMeasurableEquiv
    (deletion : ODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (z : Boltzmann.Configuration d source.incidence.lineCount)
    (link : source.incidence.Link) :
    initialLinkDistance deletion.targetWellFormed
        (deletion.definition73TransportNormalizedLineLabeling labels)
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d z)
        (deletion.linkEquiv link) =
      initialLinkDistance deletion.sourceWellFormed labels z link := by
  obtain ⟨⟨first, second⟩, ends⟩ := Sym2.mk_surjective (source.links.linkEnds link)
  change Sym2.mk first second = source.links.linkEnds link at ends
  have targetEnds := deletion.linkEnds_map link
  rw [← ends, Sym2.map_mk] at targetEnds
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk deletion.targetWellFormed _ _ _
      (deletion.bottomEndEquiv first) (deletion.bottomEndEquiv second) targetEnds,
    initialLinkDistance_eq_of_linkEnds_eq_mk deletion.sourceWellFormed labels z link
      first second ends.symm,
    deletion.bottomEndEquiv_edge, deletion.bottomEndEquiv_edge,
    deletion.lineOfEdge_map, deletion.lineOfEdge_map,
    deletion.definition73TransportNormalizedLineLabeling_apply,
    deletion.definition73TransportNormalizedLineLabeling_apply,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply]

/-- The entire printed relation transports in both directions. Individual
link contributions, including either allowed boundary value, are retained. -/
theorem initialLinkFactorRelation_definition73PhysicalConfigurationMeasurableEquiv_iff
    (deletion : ODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (z : Boltzmann.Configuration d source.incidence.lineCount) (value : ℝ) :
    InitialLinkFactorRelation deletion.targetWellFormed
        (deletion.definition73TransportNormalizedLineLabeling labels) epsilon
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d z) value ↔
      InitialLinkFactorRelation deletion.sourceWellFormed labels epsilon z value := by
  have single (link : source.incidence.Link) (contribution : ℝ) :
      InitialLinkSingleFactorRelation deletion.targetWellFormed
          (deletion.definition73TransportNormalizedLineLabeling labels) epsilon
          (deletion.definition73PhysicalConfigurationMeasurableEquiv d z)
          (deletion.linkEquiv link) contribution ↔
        InitialLinkSingleFactorRelation deletion.sourceWellFormed labels epsilon z link contribution := by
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
    (deletion : ODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.sourceWellFormed labels epsilon) :
    AdmissibleInitialLinkFactor (d := d) deletion.targetWellFormed
      (deletion.definition73TransportNormalizedLineLabeling labels) epsilon where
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
    (deletion : ODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.sourceWellFormed labels epsilon)
    (z : Boltzmann.Configuration d source.incidence.lineCount) :
    (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor).value
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d z) = factor.value z := by
  exact congrArg factor.value
    ((deletion.definition73PhysicalConfigurationMeasurableEquiv d).symm_apply_apply z)

end

end Boltzmann.Molecule.ODeletion
