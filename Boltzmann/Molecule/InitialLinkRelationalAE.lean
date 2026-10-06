module

public import Boltzmann.Molecule.AssociatedIntegral
public import Boltzmann.Statistical.ContactBoundary

/-!
# Arbitrary admissible initial-link values

Equation (3.9), printed pages 32--33. The whole relation is unique off the
actual finite family of positive-diameter contact boundaries. This is ordinary
configuration-volume AE equality, not singular associated-measure equality.

Locked source: arXiv:2408.07818v3. See docs/INITIAL_FACTOR_CHOICE_C537.md
for the exact premises, source mapping, frozen inventory and verification record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

/-- Off the ACTUAL finite contact boundaries, the entire printed relation
has a unique value, even if individual equality choices depend on the
configuration. Each original link identity and multiplicity is retained. -/
theorem InitialLinkFactorRelation.eq_of_forall_distance_ne
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence} {epsilon : ℝ}
    {z : Boltzmann.Configuration d data.incidence.lineCount} {first second : ℝ}
    (away : ∀ link, initialLinkDistance wellFormed labels z link ≠ epsilon)
    (firstPermitted : InitialLinkFactorRelation wellFormed labels epsilon z first)
    (secondPermitted : InitialLinkFactorRelation wellFormed labels epsilon z second) :
    first = second := by
  obtain ⟨firstContribution, firstAllowed, rfl⟩ := firstPermitted
  obtain ⟨secondContribution, secondAllowed, rfl⟩ := secondPermitted
  apply Finset.prod_congr rfl
  intro link _
  exact initialLinkDistanceFactorRelation_unique_of_ne (away link)
    (firstAllowed link) (secondAllowed link)

/-- The genuine original configuration volume avoids every initial-link
equality boundary. Reuse the existing pair-contact nullity theorem; no
dimension, positive particle count or loop exclusion is added. -/
theorem ae_forall_initialLinkDistance_ne
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) {epsilon : ℝ}
    (positive : 0 < epsilon) :
    ∀ᵐ z : Boltzmann.Configuration d data.incidence.lineCount ∂volume,
      ∀ link, initialLinkDistance wellFormed labels z link ≠ epsilon := by
  rw [Filter.eventually_all]
  intro link
  obtain ⟨⟨left, right⟩, ends⟩ := Sym2.mk_surjective (data.links.linkEnds link)
  change Sym2.mk left right = data.links.linkEnds link at ends
  have away := measure_eq_zero_iff_ae_notMem.mp
    (Boltzmann.Statistical.configurationContactSet_volume_zero (d := d) positive
      (labels (data.incidence.lineOfEdge left.1))
      (labels (data.incidence.lineOfEdge right.1)))
  filter_upwards [away] with z hz
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk wellFormed labels z link
    left right ends.symm]
  exact hz

/-- ANY two measurable admissible values of the WHOLE printed relation
agree under original configuration volume. Neither value must arise from
a configuration-independent deterministic boundary convention.
This is not an AE transfer to a singular associated measure. -/
theorem AdmissibleInitialLinkFactor.value_ae_eq
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence} {epsilon : ℝ}
    (first second : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (positive : 0 < epsilon) :
    first.value =ᵐ[volume] second.value := by
  filter_upwards [ae_forall_initialLinkDistance_ne (d := d) wellFormed labels positive] with z hz
  exact InitialLinkFactorRelation.eq_of_forall_distance_ne hz
    (first.satisfies z) (second.satisfies z)

end

end Boltzmann.Molecule
