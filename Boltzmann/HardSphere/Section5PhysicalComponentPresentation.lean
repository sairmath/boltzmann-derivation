module

public import Boltzmann.Molecule.Section5PhysicalRestrictionComparison
public import Boltzmann.HardSphere.SameLabelPairInteractionNaturality
public import Boltzmann.HardSphere.ReductionWitnessComparison
public import Boltzmann.HardSphere.ExactPenroseEquation527

/-!
# Actual equation-(5.27) component presentations under a physical isomorphism

The two interaction boundaries may select different complete realizations.
The SAME full incidence isomorphism transports both the line labels and raw
edge identities. All event transport is between actual reductions on the
same physical subset, not equivariance of an arbitrarily chosen rule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
noncomputable section

/-- Complete line-label preservation forces equality of the actual physical
particle subsets; this is not an additional boundary assumption. -/
theorem section5ParticleSet_eq_of_labelMap
    {N ell : ℕ} {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) =
      first.particleLabel line) : second.particleSet = first.particleSet := by
  ext label
  constructor
  · intro member
    obtain ⟨line, naming⟩ := second.lineLabelEquiv.surjective ⟨label, member⟩
    have exactLabel : second.particleLabel line = label := congrArg Subtype.val naming
    have retained := first.particleLabel_mem (iso.incidenceIso.lineEquiv.symm line)
    rw [← labels, Equiv.apply_symm_apply, exactLabel] at retained
    exact retained
  · intro member
    obtain ⟨line, naming⟩ := first.lineLabelEquiv.surjective ⟨label, member⟩
    have exactLabel : first.particleLabel line = label := congrArg Subtype.val naming
    have retained := second.particleLabel_mem (iso.incidenceIso.lineEquiv line)
    rw [labels, exactLabel] at retained
    exact retained

/-- Actual Definition-5.3 events are equivalent under a complete
same-physical-label data isomorphism. No flow naturality premise is needed. -/
theorem section5TruncatedMoleculeEvent_iff_of_labelMap
    {d N ell Lambda Gamma : ℕ} {epsilon : ℝ} {tau : NNReal}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) =
      first.particleLabel line)
    (z0 : Definition51FullConfiguration d N) :
    Definition53TruncatedMoleculeEvent truncated first z0 ↔
      Definition53TruncatedMoleculeEvent truncated second z0 := by
  have sets := section5ParticleSet_eq_of_labelMap iso labels
  constructor
  · exact definition53TruncatedMoleculeEvent_isoMap iso sets labels z0
  · apply definition53TruncatedMoleculeEvent_isoMap iso.symm sets.symm
    intro line
    simpa only [MoleculeDataIso.symm, RawIncidenceIso.symm,
      Equiv.apply_symm_apply, Definition53OneLayerCMolecule.particleLabel] using (labels (iso.incidenceIso.lineEquiv.symm line)).symm

namespace Definition510Equation527InteractionBoundary

variable {d N ell k₁ k₂ Lambda Gamma : ℕ} {epsilon : ℝ} {tau : NNReal}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau Lambda Gamma rule}
  {predicate₁ predicate₂ : Definition55ComponentRealizationPredicate N ell}
  {base₁ base₂ : Definition55FullOneLayerCMolecule N ell}
  (first : Definition510Equation527InteractionBoundary (k := k₁) truncated predicate₁ base₁)
  (second : Definition510Equation527InteractionBoundary (k := k₂) truncated predicate₂ base₂)
  (iso : PhysicalLabeledMoleculeIso
    (definition510BaseLabeledMolecule base₁) (definition510BaseLabeledMolecule base₂))
  (firstEdge : base₁.1.data.incidence.Edge) (secondEdge : base₂.1.data.incidence.Edge)
  (edgeMap : iso.dataIso.incidenceIso.edgeEquiv firstEdge = secondEdge)

include edgeMap in
/-- The independently selected singleton components are literal images. -/
theorem section5_componentSet_map :
    ({(first.components.componentEquiv
      (definition510Equation527ComponentIndexOfEdge first.components firstEdge))} :
        Finset base₁.1.data.incidence.MoleculeComponent).map iso.exactComponentEquiv.toEmbedding =
      {second.components.componentEquiv
        (definition510Equation527ComponentIndexOfEdge second.components secondEdge)} := by
  simp only [definition510Equation527ComponentIndexOfEdge, Equiv.apply_symm_apply]
  change Finset.map iso.dataIso.incidenceIso.moleculeComponentEquiv.toEmbedding
    {base₁.1.data.incidence.moleculeComponentOfEdge firstEdge} =
      {base₂.1.data.incidence.moleculeComponentOfEdge secondEdge}
  exact (Finset.map_singleton iso.dataIso.incidenceIso.moleculeComponentEquiv.toEmbedding
    (base₁.1.data.incidence.moleculeComponentOfEdge firstEdge)).trans
      (congrArg (fun component => ({component} : Finset _))
        ((iso.exactComponentEquiv_componentOfEdge firstEdge).trans
          (congrArg base₂.1.data.incidence.moleculeComponentOfEdge edgeMap)))

/-- The actual component molecules on the two sides have a complete
five-carrier data isomorphism, built from their actual restrictions. -/
def section5_componentDataIso :
    MoleculeDataIso
      (definition510Equation527ComponentMoleculeOfEdge first.components firstEdge).data
      (definition510Equation527ComponentMoleculeOfEdge second.components secondEdge).data :=
  iso.section5RealizationDataIso _ _
    (first.section5_componentSet_map second iso firstEdge secondEdge edgeMap)
    (first.componentRestrictionOfEdge firstEdge)
    (second.componentRestrictionOfEdge secondEdge)

/-- The component comparison reads exactly the same ambient physical line. -/
theorem section5_componentLineReader
    (line : (definition510Equation527ComponentMoleculeOfEdge first.components firstEdge
      ).data.incidence.Line) :
    ((second.componentRestrictionOfEdge secondEdge).lineEquiv.symm
      ((first.section5_componentDataIso second iso firstEdge secondEdge edgeMap
        ).incidenceIso.lineEquiv line)).1 =
      iso.dataIso.incidenceIso.lineEquiv
        ((first.componentRestrictionOfEdge firstEdge).lineEquiv.symm line).1 :=
  iso.section5RealizationDataIso_lineReader _ _ _ _ _ line

/-- Physical particle labels are preserved by the SAME data isomorphism. -/
theorem section5_componentLabel_map
    (line : (definition510Equation527ComponentMoleculeOfEdge first.components firstEdge
      ).data.incidence.Line) :
    (definition510Equation527ComponentMoleculeOfEdge second.components secondEdge).particleLabel
      ((first.section5_componentDataIso second iso firstEdge secondEdge edgeMap
        ).incidenceIso.lineEquiv line) =
      (definition510Equation527ComponentMoleculeOfEdge first.components firstEdge).particleLabel line := by
  let mappedLine := (first.section5_componentDataIso second iso firstEdge secondEdge edgeMap
    ).incidenceIso.lineEquiv line
  have right := second.componentLineLabel _
    ((second.componentRestrictionOfEdge secondEdge).lineEquiv.symm mappedLine)
  have left := first.componentLineLabel _
    ((first.componentRestrictionOfEdge firstEdge).lineEquiv.symm line)
  simp only [Equiv.apply_symm_apply] at right left
  rw [right, first.section5_componentLineReader second iso firstEdge secondEdge edgeMap]
  apply Subtype.ext
  change (definition510BaseLabeledMolecule base₂).labels
    (iso.dataIso.incidenceIso.lineEquiv
      ((first.componentRestrictionOfEdge firstEdge).lineEquiv.symm line).1) = _
  rw [iso.label_map]
  exact congrArg Subtype.val left.symm

/-- The particular realized overlap edge is preserved AS AN EDGE. -/
theorem section5_realizedEdge_map :
    (first.section5_componentDataIso second iso firstEdge secondEdge edgeMap
      ).incidenceIso.edgeEquiv (first.realizedEdge firstEdge) =
      second.realizedEdge secondEdge := by
  apply (second.componentRestrictionOfEdge secondEdge).edgeEquiv.symm.injective
  apply Subtype.ext
  have reader := iso.section5RealizationDataIso_edgeReader _ _
    (first.section5_componentSet_map second iso firstEdge secondEdge edgeMap)
    (first.componentRestrictionOfEdge firstEdge)
    (second.componentRestrictionOfEdge secondEdge) (first.realizedEdge firstEdge)
  have input : ((first.componentRestrictionOfEdge firstEdge).edgeEquiv.symm
      (first.realizedEdge firstEdge)).1 = firstEdge :=
    congrArg Subtype.val ((first.componentRestrictionOfEdge firstEdge).edgeEquiv.symm_apply_apply
      (first.restrictedSourceEdge firstEdge))
  have output : ((second.componentRestrictionOfEdge secondEdge).edgeEquiv.symm
      (second.realizedEdge secondEdge)).1 = secondEdge :=
    congrArg Subtype.val ((second.componentRestrictionOfEdge secondEdge).edgeEquiv.symm_apply_apply
      (second.restrictedSourceEdge secondEdge))
  exact reader.trans ((congrArg iso.dataIso.incidenceIso.edgeEquiv input).trans
    (edgeMap.trans output.symm))

include iso edgeMap in
/-- Each actual component event, including its no-unexpected-precollision
clause, is independent of the complete component presentation. -/
theorem section5_componentEvent_iff (z0 : Definition51FullConfiguration d N) :
    Definition53TruncatedMoleculeEvent truncated
      (definition510Equation527ComponentMoleculeOfEdge first.components firstEdge) z0 ↔
    Definition53TruncatedMoleculeEvent truncated
      (definition510Equation527ComponentMoleculeOfEdge second.components secondEdge) z0 :=
  section5TruncatedMoleculeEvent_iff_of_labelMap
    (first.section5_componentDataIso second iso firstEdge secondEdge edgeMap)
    (first.section5_componentLabel_map second iso firstEdge secondEdge edgeMap) z0

end Definition510Equation527InteractionBoundary
end
end Boltzmann.HardSphere
