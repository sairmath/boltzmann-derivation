module

public import Boltzmann.Molecule.Definition73MoleculeIsoRegularEvent
public import Boltzmann.Molecule.Definition73ODeletionInitialLinkFactor

/-!
# Original physical labels and initial-link factors under molecule isomorphism

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.7 and 3.22,
printed pages 25--27 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
printed pages 64--67. These are explicit bridges for the existing carriers,
not a replacement definition or a termwise inference from total mass.
Actual physical labels, initial-link boundary choices, signed atom clocks,
whole strict D, original minus shifts and the E-star normalization remain.
The associated-integral conclusions are regular-only and integrate all
bottom ends. No unrestricted Delta, physical-prescription or full
Proposition 7.5 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Classical MeasureTheory
open scoped BigOperators

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- Actual finite particle counts agree under the existing exact isomorphism. -/
theorem definition73LineCount_eq (iso : MoleculeDataIso source target) :
    source.incidence.lineCount = target.incidence.lineCount := by
  simpa only [RawIncidence.particleLineNumber_eq_lineCount] using
    iso.particleLineNumber_eq.symm

/-- Transport original physical names with the explicit actual count cast. -/
def definition73TransportNormalizedLineLabeling (iso : MoleculeDataIso source target)
    (labels : NormalizedLineLabeling source.incidence) :
    NormalizedLineLabeling target.incidence :=
  iso.incidenceIso.lineEquiv.symm |>.trans labels |>.trans (finCongr iso.definition73LineCount_eq)

/-- The transported label on each actual line is the original particle name. -/
theorem definition73TransportNormalizedLineLabeling_apply
    (iso : MoleculeDataIso source target) (labels : NormalizedLineLabeling source.incidence)
    (line : source.incidence.Line) :
    iso.definition73TransportNormalizedLineLabeling labels (iso.incidenceIso.lineEquiv line) =
      finCongr iso.definition73LineCount_eq (labels line) := by
  simp only [definition73TransportNormalizedLineLabeling, Equiv.trans_apply,
    Equiv.symm_apply_apply]

/-- The physical-configuration chart uses the literal actual particle-count cast. -/
def definition73PhysicalConfigurationMeasurableEquiv
    (iso : MoleculeDataIso source target) (d : ℕ) :
    Boltzmann.Configuration d source.incidence.lineCount ≃ᵐ
      Boltzmann.Configuration d target.incidence.lineCount :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin target.incidence.lineCount =>
    Boltzmann.PhasePoint d) (finCongr iso.definition73LineCount_eq)

/-- Every physical particle retains its phase under the actual count cast. -/
theorem definition73PhysicalConfigurationMeasurableEquiv_apply
    (iso : MoleculeDataIso source target)
    (z : Boltzmann.Configuration d source.incidence.lineCount)
    (particle : Fin source.incidence.lineCount) :
    iso.definition73PhysicalConfigurationMeasurableEquiv d z
        (finCongr iso.definition73LineCount_eq particle) = z particle :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin target.incidence.lineCount => Boltzmann.PhasePoint d)
    (finCongr iso.definition73LineCount_eq) z particle

/-- Every original link keeps its actual physical separation under the
genuine link, bottom-end, line and particle-count maps. -/
theorem initialLinkDistance_definition73PhysicalConfigurationMeasurableEquiv
    (iso : MoleculeDataIso source target) (hWF : source.WellFormed)
    (labels : NormalizedLineLabeling source.incidence)
    (z : Boltzmann.Configuration d source.incidence.lineCount)
    (link : source.incidence.Link) :
    initialLinkDistance (iso.wellFormed hWF)
        (iso.definition73TransportNormalizedLineLabeling labels)
        (iso.definition73PhysicalConfigurationMeasurableEquiv d z)
        (iso.incidenceIso.linkEquiv link) =
      initialLinkDistance hWF labels z link := by
  obtain ⟨⟨first, second⟩, ends⟩ := Sym2.mk_surjective (source.links.linkEnds link)
  change Sym2.mk first second = source.links.linkEnds link at ends
  have targetEnds := iso.linkEnds_map link
  rw [← ends, Sym2.map_mk] at targetEnds
  have owner (edge : source.incidence.BottomEnd) :
      target.incidence.lineOfEdge (iso.incidenceIso.bottomEndEquiv edge).1 =
        iso.incidenceIso.lineEquiv (source.incidence.lineOfEdge edge.1) :=
    iso.incidenceIso.lineOfEdge_map edge.1
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk (iso.wellFormed hWF) _ _ _
      (iso.incidenceIso.bottomEndEquiv first) (iso.incidenceIso.bottomEndEquiv second) targetEnds,
    initialLinkDistance_eq_of_linkEnds_eq_mk hWF labels z link
      first second ends.symm,
    owner, owner,
    iso.definition73TransportNormalizedLineLabeling_apply,
    iso.definition73TransportNormalizedLineLabeling_apply,
    iso.definition73PhysicalConfigurationMeasurableEquiv_apply,
    iso.definition73PhysicalConfigurationMeasurableEquiv_apply]

/-- The entire printed relation transports in both directions. Individual
link contributions, including either allowed boundary value, are retained. -/
theorem initialLinkFactorRelation_definition73PhysicalConfigurationMeasurableEquiv_iff
    (iso : MoleculeDataIso source target) (hWF : source.WellFormed)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (z : Boltzmann.Configuration d source.incidence.lineCount) (value : ℝ) :
    InitialLinkFactorRelation (iso.wellFormed hWF)
        (iso.definition73TransportNormalizedLineLabeling labels) epsilon
        (iso.definition73PhysicalConfigurationMeasurableEquiv d z) value ↔
      InitialLinkFactorRelation hWF labels epsilon z value := by
  have single (link : source.incidence.Link) (contribution : ℝ) :
      InitialLinkSingleFactorRelation (iso.wellFormed hWF)
          (iso.definition73TransportNormalizedLineLabeling labels) epsilon
          (iso.definition73PhysicalConfigurationMeasurableEquiv d z)
          (iso.incidenceIso.linkEquiv link) contribution ↔
        InitialLinkSingleFactorRelation hWF labels epsilon z link contribution := by
    unfold InitialLinkSingleFactorRelation
    rw [iso.initialLinkDistance_definition73PhysicalConfigurationMeasurableEquiv hWF labels z link]
  constructor
  · rintro ⟨contribution, permitted, product⟩
    refine ⟨contribution ∘ iso.incidenceIso.linkEquiv,
      fun link => (single link _).mp (permitted (iso.incidenceIso.linkEquiv link)), ?_⟩
    rw [product]
    simpa only [RawIncidence.linkFinset, Function.comp_apply] using
      (iso.incidenceIso.linkEquiv.prod_comp contribution).symm
  · rintro ⟨contribution, permitted, product⟩
    refine ⟨contribution ∘ iso.incidenceIso.linkEquiv.symm, ?_, ?_⟩
    · intro link
      obtain ⟨original, rfl⟩ := iso.incidenceIso.linkEquiv.surjective link
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        (single original _).mpr (permitted original)
    · rw [product]
      simpa only [RawIncidence.linkFinset, Function.comp_apply] using
        (iso.incidenceIso.linkEquiv.symm.prod_comp contribution).symm

/-- Construct the actual target admissible initial-link factor by pullback
of the original value function, without selecting a new equality convention. -/
def definition73TransportAdmissibleInitialLinkFactor
    (iso : MoleculeDataIso source target) (hWF : source.WellFormed)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon) :
    AdmissibleInitialLinkFactor (d := d) (iso.wellFormed hWF)
      (iso.definition73TransportNormalizedLineLabeling labels) epsilon where
  value := factor.value ∘ (iso.definition73PhysicalConfigurationMeasurableEquiv d).symm
  satisfies z := by
    have transported :=
      (iso.initialLinkFactorRelation_definition73PhysicalConfigurationMeasurableEquiv_iff
        hWF labels epsilon ((iso.definition73PhysicalConfigurationMeasurableEquiv d).symm z)
        (factor.value ((iso.definition73PhysicalConfigurationMeasurableEquiv d).symm z))).mpr
        (factor.satisfies _)
    simpa only [MeasurableEquiv.apply_symm_apply, Function.comp_apply] using transported
  measurable_value := factor.measurable_value.comp
    (iso.definition73PhysicalConfigurationMeasurableEquiv d).symm.measurable

/-- The constructed factor keeps the exact original value on the same
physical configuration, not merely an almost-everywhere branch agreement. -/
theorem definition73TransportAdmissibleInitialLinkFactor_value
    (iso : MoleculeDataIso source target) (hWF : source.WellFormed)
    (labels : NormalizedLineLabeling source.incidence) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon)
    (z : Boltzmann.Configuration d source.incidence.lineCount) :
    (iso.definition73TransportAdmissibleInitialLinkFactor hWF labels epsilon factor).value
        (iso.definition73PhysicalConfigurationMeasurableEquiv d z) = factor.value z := by
  exact congrArg factor.value
    ((iso.definition73PhysicalConfigurationMeasurableEquiv d).symm_apply_apply z)

end

end Boltzmann.Molecule.MoleculeDataIso
