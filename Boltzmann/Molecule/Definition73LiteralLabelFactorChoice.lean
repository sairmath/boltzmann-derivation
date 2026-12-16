module

public import Boltzmann.Molecule.Definition73LiteralFactorChoice

/-!
# Exact bottom charts for independent labels and factors

Equations (3.9), (7.5)--(7.8). Every original unordered bottom-end pair is
preserved through both actual normalized-label charts. Whole weights agree AE
under original all-bottom volume, retaining all density factors and minus shifts.

Locked source: arXiv:2408.07818v3. See docs/INITIAL_FACTOR_CHOICE_C537.md
for the exact premises, source mapping, frozen inventory and verification record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

/-- At the ACTUAL normalized-bottom charts, every original unordered
initial link has exactly the same separation for any two normalized labels.
Both charts and their endpoint readers are explicit; no label is erased. -/
theorem initialLinkDistance_normalizedBottom_label_eq
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (firstLabels secondLabels : NormalizedLineLabeling data.incidence)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (link : data.incidence.Link) :
    initialLinkDistance wellFormed firstLabels
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wellFormed.lineEndWellFormed firstLabels d bottom) link =
      initialLinkDistance wellFormed secondLabels
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wellFormed.lineEndWellFormed secondLabels d bottom) link := by
  obtain ⟨⟨left, right⟩, ends⟩ := Sym2.mk_surjective (data.links.linkEnds link)
  change Sym2.mk left right = data.links.linkEnds link at ends
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk wellFormed firstLabels _ link
      left right ends.symm,
    initialLinkDistance_eq_of_linkEnds_eq_mk wellFormed secondLabels _ link
      left right ends.symm]
  simp only [definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply,
    wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]

/-- The ENTIRE printed relation corresponds pointwise between the two
genuine bottom/normalized-label charts, preserving every link contribution
and BOTH allowed equality branches. No measurable contribution choice is used. -/
theorem initialLinkFactorRelation_normalizedBottom_label_iff
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed)
    (firstLabels secondLabels : NormalizedLineLabeling data.incidence)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (value : ℝ) :
    InitialLinkFactorRelation wellFormed firstLabels epsilon
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wellFormed.lineEndWellFormed firstLabels d bottom) value ↔
      InitialLinkFactorRelation wellFormed secondLabels epsilon
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wellFormed.lineEndWellFormed secondLabels d bottom) value := by
  have single (link : data.incidence.Link) (contribution : ℝ) :
      InitialLinkSingleFactorRelation wellFormed firstLabels epsilon
          (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            wellFormed.lineEndWellFormed firstLabels d bottom) link contribution ↔
        InitialLinkSingleFactorRelation wellFormed secondLabels epsilon
          (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            wellFormed.lineEndWellFormed secondLabels d bottom) link contribution := by
    unfold InitialLinkSingleFactorRelation
    rw [initialLinkDistance_normalizedBottom_label_eq wellFormed
      firstLabels secondLabels bottom link]
  constructor
  · rintro ⟨contribution, permitted, product⟩
    exact ⟨contribution, fun link => (single link _).mp (permitted link), product⟩
  · rintro ⟨contribution, permitted, product⟩
    exact ⟨contribution, fun link => (single link _).mpr (permitted link), product⟩

/-- Under original ALL-bottom volume, complete literal weights are
independent of BOTH normalized labels and arbitrary admissible whole
initial-link values. The common density product and original minus shifts
are untouched; boundary equality is asserted only almost everywhere. -/
theorem definition73LiteralEquation78BottomWeight_label_factor_ae_eq
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (firstLabels secondLabels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (first : AdmissibleInitialLinkFactor (d := d) wellFormed firstLabels epsilon)
    (second : AdmissibleInitialLinkFactor (d := d) wellFormed secondLabels epsilon)
    (positive : 0 < epsilon) :
    definition73LiteralEquation78BottomWeight lowest firstLabels tau fA first =ᵐ[volume]
      definition73LiteralEquation78BottomWeight lowest secondLabels tau fA second := by
  have away :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) wellFormed.lineEndWellFormed firstLabels).quasiMeasurePreserving.ae
        (ae_forall_initialLinkDistance_ne (d := d) wellFormed firstLabels positive)
  filter_upwards [away] with bottom haway
  have secondAtFirst :=
    (initialLinkFactorRelation_normalizedBottom_label_iff wellFormed firstLabels secondLabels
      epsilon bottom (second.value (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        wellFormed.lineEndWellFormed secondLabels d bottom))).mpr (second.satisfies _)
  have values := InitialLinkFactorRelation.eq_of_forall_distance_ne haway
    (first.satisfies _) secondAtFirst
  unfold definition73LiteralEquation78BottomWeight
  rw [values]

end

end Boltzmann.Molecule
