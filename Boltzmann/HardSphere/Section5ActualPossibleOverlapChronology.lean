module

public import Boltzmann.HardSphere.Section5CanonicalContactIdentity
public import Boltzmann.HardSphere.Section5ComponentProductContactRegularity
public import Boltzmann.HardSphere.Section5ActualAEContactGeometry

/-!
# Genuine chronological uniqueness of original possible-overlap contacts

The actual ambient history assembled from all component BODY witnesses has
unique geometric contact pairs. Its original physical readers lift each
Definition-5.3 contact to that history. The proved time/pair readback then
identifies the ORIGINAL possible overlap, including all original edge
positions. One full-input conull set precedes every witness, pair and time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
  {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}

/-- Exact component history readers turn an original two-component
precollision into contact of the SAME two native ambient particle lines. -/
theorem possibleOverlap_nativeContact
    {gamma : RawTrajectory d base.1.data.incidence.lineCount}
    (reads : ∀ (edge : base.1.data.incidence.Edge) query, query ≤ tau →
      gamma query (Identity.equivFin (base.1.data.incidence.lineOfEdge edge)) =
        moleculePartialTrajectory hd positive Lambda Gamma (componentMolecule base edge) initial
          query (Identity.equivFin ((componentMolecule base edge).data.incidence.lineOfEdge
            (componentEdge base edge))))
    {overlap : Definition510PossibleOverlap base}
    {context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial}
    {time : ℝ≥0}
    (contact : EdgePrecollisionAt context (componentEdge base overlap.firstEdge)
      (componentEdge base overlap.secondEdge) time) :
    Precollisional epsilon
      (gamma time (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.firstEdge)))
      (gamma time (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.secondEdge))) := by
  have pair := contact.2.2.2
  rw [Definition53DisjointMoleculePair.edgeParticlePair,
    particlePairPrecollisionalAt_distinctParticlePair_iff] at pair
  obtain ⟨normal, _, precursor⟩ := pair
  rw [composedUnionTrajectory_firstEdgeParticle, composedUnionTrajectory_secondEdgeParticle] at precursor
  rw [reads overlap.firstEdge time contact.1.2, reads overlap.secondEdge time contact.1.2]
  exact ⟨normal, precursor⟩

/-- The canonical restriction labels recover the original ambient edge
owners from the already constructed complete component history readers. -/
theorem canonicalComponentHistory_edgeRead
    {gamma : RawTrajectory d base.1.data.incidence.lineCount}
    (reads : ∀ index, ∀ query ≤ tau,
      ∀ line : ((definition55CanonicalIndexedComponentFamily base).component index).data.incidence.Line,
        gamma query (Identity.equivFin
          (((Classical.choose ((definition55CanonicalIndexedComponentFamily base).realizesComponent index)).lineEquiv.symm line).1)) =
          moleculePartialTrajectory hd positive Lambda Gamma
            ((definition55CanonicalIndexedComponentFamily base).component index) initial query (Identity.equivFin line)) :
    ∀ (edge : base.1.data.incidence.Edge) query, query ≤ tau →
      gamma query (Identity.equivFin (base.1.data.incidence.lineOfEdge edge)) =
        moleculePartialTrajectory hd positive Lambda Gamma (componentMolecule base edge) initial
          query (Identity.equivFin ((componentMolecule base edge).data.incidence.lineOfEdge
            (componentEdge base edge))) := by
  let family := definition55CanonicalIndexedComponentFamily base
  let restrictions := fun index => Classical.choose (family.realizesComponent index)
  intro edge query bounded
  let index := definition510Equation527ComponentIndexOfEdge family edge
  let line := (componentMolecule base edge).data.incidence.lineOfEdge (componentEdge base edge)
  have named := (Classical.choose_spec (family.realizesComponent index))
    ((restrictions index).lineEquiv.symm line)
  change (family.component index).particleLabel
    ((restrictions index).lineEquiv ((restrictions index).lineEquiv.symm line)) = _ at named
  rw [Equiv.apply_symm_apply] at named
  have lineRead : ((restrictions index).lineEquiv.symm line).1 =
      base.1.data.incidence.lineOfEdge edge :=
    base.1.lineLabelEquiv.injective (Subtype.ext
      (named.symm.trans (componentEdge_particleLabel base edge)))
  have result := reads index query bounded line
  rw [lineRead] at result
  exact result

/-- On component BODY support, two original possible overlaps cannot
contact at the same time unless they are the SAME original edge-pair index.
One physical AE set precedes ALL component witnesses, original contacts and
contact times. Positive interaction, a selected time or a chronology is not
an extra premise, so this applies simultaneously to every selected forest. -/
theorem ae_possibleOverlap_contact_time_injective
    (hd : 2 ≤ d) (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (_witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1
          ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (first second : Definition510PossibleOverlap base)
        (firstContext : EdgeContext hd positive Lambda Gamma tau.1 (possibleOverlapMolecules base first) initial)
        (secondContext : EdgeContext hd positive Lambda Gamma tau.1 (possibleOverlapMolecules base second) initial)
        (firstTime secondTime : ℝ≥0),
        EdgePrecollisionAt firstContext (componentEdge base first.firstEdge)
          (componentEdge base first.secondEdge) firstTime →
        EdgePrecollisionAt secondContext (componentEdge base second.firstEdge)
          (componentEdge base second.secondEdge) secondTime →
        firstTime = secondTime → first = second := by
  let family := definition55CanonicalIndexedComponentFamily base
  filter_upwards [ae_componentWitnesses_contactRegularAmbientHistory hd positive Lambda Gamma tau family]
    with initial assembled
  intro witnesses first second firstContext secondContext firstTime secondTime firstContact secondContact sameTime
  subst secondTime
  obtain ⟨gamma, _reduction, _admissible, _named, _domain, regular, reads⟩ := assembled witnesses
  have edgeRead := canonicalComponentHistory_edgeRead base reads
  obtain ⟨firstNormal, firstPre⟩ := possibleOverlap_nativeContact base edgeRead firstContact
  obtain ⟨secondNormal, secondPre⟩ := possibleOverlap_nativeContact base edgeRead secondContact
  have firstDistance := contactAtNormal_dist positive.le firstPre.1
  have secondDistance := contactAtNormal_dist positive.le secondPre.1
  have unique := (regular firstTime firstContact.1.2).2
    (Identity.equivFin (base.1.data.incidence.lineOfEdge first.firstEdge))
    (Identity.equivFin (base.1.data.incidence.lineOfEdge first.secondEdge))
    (Identity.equivFin (base.1.data.incidence.lineOfEdge second.firstEdge))
    (Identity.equivFin (base.1.data.incidence.lineOfEdge second.secondEdge))
    (Identity.equivFin.injective.ne first.firstLine_ne_secondLine)
    (Identity.equivFin.injective.ne second.firstLine_ne_secondLine)
    firstDistance secondDistance
  have samePair : Sym2.mk (base.1.particleLabel (base.1.data.incidence.lineOfEdge first.firstEdge))
        (base.1.particleLabel (base.1.data.incidence.lineOfEdge first.secondEdge)) =
      Sym2.mk (base.1.particleLabel (base.1.data.incidence.lineOfEdge second.firstEdge))
        (base.1.particleLabel (base.1.data.incidence.lineOfEdge second.secondEdge)) := by
    apply Sym2.eq_iff.mpr
    rcases unique with direct | swapped
    · exact Or.inl ⟨congrArg base.1.particleLabel (Identity.equivFin.injective direct.1),
        congrArg base.1.particleLabel (Identity.equivFin.injective direct.2)⟩
    · exact Or.inr ⟨congrArg base.1.particleLabel (Identity.equivFin.injective swapped.1),
        congrArg base.1.particleLabel (Identity.equivFin.injective swapped.2)⟩
  exact possibleOverlap_eq_of_same_contact_time_pair base witnesses first second firstTime
    ((edgePrecollisionAt_context_iff firstContext (canonicalOverlapContext base witnesses first) _ _ _).mp firstContact)
    ((edgePrecollisionAt_context_iff secondContext (canonicalOverlapContext base witnesses second) _ _ _).mp secondContact)
    samePair

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
