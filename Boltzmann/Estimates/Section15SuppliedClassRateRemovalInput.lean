module

public import Boltzmann.Estimates.Section15SuppliedClassRateBlocksIntegral
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalQualification
public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Molecule.ComponentRestrictionInitialLinkFactor
public import Boltzmann.Kinetic.FreeTransport

/-!
# Section 15: the regular qualified input of `M°` and the pointwise removal factorization

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3
assuming Proposition 15.1): the isolated empty top roots `J(M)` (`isoLines`) are
removed, `M° = removal M` is the canonical complete-component restriction of
`M` to `keptComponents M`.

* `removalInput`: the regular qualified input of `M°` read from a regular
  qualified input of `M`: the same dimension, width and `f^A`, the inherited
  full and lowest-layer facts, the identity labels, every retained link with its
  original boundary convention (`removalLinkOf`), the canonical presentations.
* The complementary block `T` (`c ∈ T ↔ c ∉ keptComponents M`, e.g. the
  complement) carries exactly the lines of `J(M)`: it has no atom, it is full
  and its particle lines are `J(M)`.
* `originalPlusQ_eq_removal_mul`: at every all-edge state, the qualified PLUS
  magnitude of `M` is the qualified PLUS magnitude of `M°` at the canonical
  pullback, times one factor `|f^A(t₀, x + t₀ v, v)|` per bottom end of `T`,
  `t₀ = (ℓ − 1)τ` (`topStartTime`). The gain scalar, the time domain and the
  relaxed link product are unchanged; the bottom density product splits along
  the kept and the removed bottom ends.

Nonclaims: no integral is computed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateRemoval

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open ActualNativeFreeSpine ComponentRestrictionConstruction
open Section15QuantitativeTreeRemoval Section15QuantitativeCount
open Proposition97Qualified
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## The regular input of `M°` -/

/-- The regular qualified input of `M°`: same dimension, width and `f^A`, the
inherited fullness and lowest layer, identity labels, the original boundary
convention on every retained link, canonical presentations. -/
def removalInput {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (input : Proposition97Qualified.QualifiedSourceInput source .regular d epsilon) :
    Proposition97Qualified.QualifiedSourceInput (removal source) .regular d epsilon where
  dimension := input.dimension
  full := removal_isFull source input.full
  lowest := input.lowest
  labels := Identity.equivFin
  tau := input.tau
  fA := input.fA
  initialLinks := fun link => input.initialLinks (removalLinkOf source link)
  presentations := (removal source).molecule.wellFormed.definition73AtomBranchPresentationFamily

/-! ## The complementary block of `J(M)` -/

section Complement

variable (source : InitialGainMolecule)
  (T : Finset source.molecule.data.incidence.MoleculeComponent)
  (hT : ∀ c, c ∈ T ↔ c ∉ keptComponents source)

include hT in
/-- An edge of the complementary block lies on an isolated top root. -/
theorem isolated_of_edgeIn_compl (edge : source.molecule.data.incidence.Edge)
    (member : source.molecule.data.EdgeInMoleculeComponents T edge) :
    IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge) := by
  have notKept : ¬ source.molecule.data.EdgeInMoleculeComponents (keptComponents source) edge :=
    (hT _).mp member
  by_contra notIsolated
  exact notKept ((edgeIn_keptComponents_iff edge).mpr notIsolated)

include hT in
/-- The complementary block has no atom. -/
theorem compl_isEmpty_atom :
    IsEmpty (componentRestrictionData source.molecule.data source.molecule.wellFormed T).incidence.Atom := by
  refine ⟨fun atom => ?_⟩
  let retained :=
    (canonicalComponentRestrictionRealization source.molecule.wellFormed T).atomEquiv.symm atom
  obtain ⟨edge, side, member, incident⟩ :=
    (source.molecule.data.mem_atomsInMoleculeComponents_iff T retained.1).mp retained.2
  exact not_isolated_of_edgeAtAtomOnSide source incident
    (isolated_of_edgeIn_compl source T hT edge member)

/-- The complementary block of a full molecule is full. -/
theorem compl_isFull (full : source.molecule.data.IsFull) :
    (componentRestrictionData source.molecule.data source.molecule.wellFormed T).IsFull := by
  change (componentRestrictionIncidence source.molecule.data source.molecule.wellFormed T).IsFull
  change source.molecule.data.incidence.IsFull at full
  rw [RawIncidence.isFull_iff_no_fixedEnd] at full ⊢
  intro edge
  exact full (((componentRestrictionEdgeNaming source.molecule.data T).symm edge).1)

include hT in
/-- The particle lines of the complementary block are exactly `J(M)`. -/
theorem compl_lineCount :
    (componentRestrictionData source.molecule.data source.molecule.wellFormed T).incidence.lineCount =
      (isoLines source).card := by
  change (source.molecule.data.linesInMoleculeComponents
    source.molecule.wellFormed.lineEndWellFormed T).card = _
  congr 1
  ext line
  rw [MoleculeData.mem_linesInMoleculeComponents_iff, isoLines_eq_filter source, Finset.mem_filter]
  have kept := lineIn_keptComponents_iff (source := source) line
  unfold MoleculeData.LineInMoleculeComponents at kept ⊢
  rw [hT]
  constructor
  · intro notKept
    refine ⟨RawIncidence.mem_lineFinset _ _, ?_⟩
    by_contra notIsolated
    exact notKept (kept.mpr notIsolated)
  · rintro ⟨_, isolated⟩ member
    exact kept.mp member isolated

include hT in
/-- The complementary block has one bottom end per line of `J(M)`. -/
theorem compl_card_bottomEnd
    [Fintype (componentRestrictionData source.molecule.data source.molecule.wellFormed T).incidence.BottomEnd] :
    Fintype.card
        (componentRestrictionData source.molecule.data source.molecule.wellFormed T).incidence.BottomEnd =
      (isoLines source).card := by
  rw [← Fintype.card_congr (canonicalRestrictionWellFormed source.molecule.wellFormed
    T).lineEndWellFormed.lineEquivBottomEnd, Identity.card]
  exact compl_lineCount source T hT

include hT in
/-- Every bottom end of the complementary block starts at `(ℓ − 1)τ`. -/
theorem compl_bottomEndStartTime (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (bottom : (componentRestrictionData source.molecule.data source.molecule.wellFormed
      T).incidence.BottomEnd) :
    definition73BottomEndStartTime lowest tau
        ((bottomEndNaming source.molecule.wellFormed T).symm bottom).1 =
      topStartTime source tau := by
  have isolated := isolated_of_edgeIn_compl source T hT _
    ((bottomEndNaming source.molecule.wellFormed T).symm bottom).2
  unfold definition73BottomEndStartTime topStartTime LayerData.startLayerOfBottomEnd
  rw [isolated.2.2.1]

end Complement

/-! ## Splitting the bottom ends along two complementary blocks -/

/-- A finite product over the bottom ends splits along two complementary
canonical block restrictions. -/
theorem prod_bottomEnd_compl {β : Type*} [CommMonoid β] (data : MoleculeData)
    (wf : data.WellFormed) (S T : Finset data.incidence.MoleculeComponent)
    (hT : ∀ c, c ∈ T ↔ c ∉ S) [Fintype data.incidence.BottomEnd]
    [Fintype (componentRestrictionData data wf S).incidence.BottomEnd]
    [Fintype (componentRestrictionData data wf T).incidence.BottomEnd]
    (φ : data.incidence.BottomEnd → β) :
    ∏ e, φ e =
      (∏ e : (componentRestrictionData data wf S).incidence.BottomEnd,
          φ ((bottomEndNaming wf S).symm e).1) *
        ∏ e : (componentRestrictionData data wf T).incidence.BottomEnd,
          φ ((bottomEndNaming wf T).symm e).1 := by
  let toSum : (componentRestrictionData data wf S).incidence.BottomEnd ⊕
      (componentRestrictionData data wf T).incidence.BottomEnd → data.incidence.BottomEnd :=
    Sum.elim (fun e => ((bottomEndNaming wf S).symm e).1)
      (fun e => ((bottomEndNaming wf T).symm e).1)
  have bijective : Function.Bijective toSum := by
    constructor
    · rintro (a | a) (b | b) same
      · exact congrArg Sum.inl ((bottomEndNaming wf S).symm.injective (Subtype.ext same))
      · exfalso
        have inS : data.incidence.moleculeComponentOfEdge
            (((bottomEndNaming wf S).symm a).1).1 ∈ S := ((bottomEndNaming wf S).symm a).2
        have inT : data.incidence.moleculeComponentOfEdge
            (((bottomEndNaming wf T).symm b).1).1 ∈ T := ((bottomEndNaming wf T).symm b).2
        change ((bottomEndNaming wf S).symm a).1 = ((bottomEndNaming wf T).symm b).1 at same
        rw [same] at inS
        exact (hT _).mp inT inS
      · exfalso
        have inT : data.incidence.moleculeComponentOfEdge
            (((bottomEndNaming wf T).symm a).1).1 ∈ T := ((bottomEndNaming wf T).symm a).2
        have inS : data.incidence.moleculeComponentOfEdge
            (((bottomEndNaming wf S).symm b).1).1 ∈ S := ((bottomEndNaming wf S).symm b).2
        change ((bottomEndNaming wf T).symm a).1 = ((bottomEndNaming wf S).symm b).1 at same
        rw [same] at inT
        exact (hT _).mp inT inS
      · exact congrArg Sum.inr ((bottomEndNaming wf T).symm.injective (Subtype.ext same))
    · intro e
      by_cases member : data.incidence.moleculeComponentOfEdge e.1 ∈ S
      · refine ⟨Sum.inl (bottomEndNaming wf S ⟨e, member⟩), ?_⟩
        change ((bottomEndNaming wf S).symm (bottomEndNaming wf S ⟨e, member⟩)).1 = e
        rw [Equiv.symm_apply_apply]
      · refine ⟨Sum.inr (bottomEndNaming wf T ⟨e, (hT _).mpr member⟩), ?_⟩
        change ((bottomEndNaming wf T).symm
          (bottomEndNaming wf T ⟨e, (hT _).mpr member⟩)).1 = e
        rw [Equiv.symm_apply_apply]
  calc
    ∏ e, φ e = ∏ x, φ (toSum x) :=
      (Fintype.prod_bijective toSum bijective _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.prod_sum_type _

/-- The qualified PLUS magnitude read on an all-edge state. -/
theorem originalPlusQ_symm {source : InitialGainMolecule} {family : Family} {d : ℕ}
    {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw) =
      source.gain.factor d epsilon *
        if raw.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau then
          input.bottomWeight (definition73BottomEndPhaseRestriction raw.1)
        else 0 := by
  unfold QualifiedSourceInput.originalPlusQ
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

/-! ## The pointwise factorization -/

section Pointwise

variable (source : InitialGainMolecule) {d : ℕ} {epsilon : ℝ}

/-- The gain scalar of `M°` is that of `M` (no gain end is dropped). -/
theorem removal_gain_factor (d : ℕ) (epsilon : ℝ) :
    (removal source).gain.factor d epsilon = source.gain.factor d epsilon := by
  unfold InitialGainSet.factor
  rw [removal_gain_card]

/-- The real time domain of `M°` at the pulled-back clocks is that of `M`. -/
theorem removal_timeDomain_iff (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes source.molecule.data.incidence) :
    (fun atom => times (removalAtomOf source atom)) ∈
        definition73RealAssociatedTimeDomain (removal source).molecule.data.layers tau ↔
      times ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers tau := by
  rw [mem_definition73RealAssociatedTimeDomain_iff, mem_definition73RealAssociatedTimeDomain_iff]
  constructor
  · rintro ⟨window, order⟩
    refine ⟨fun atom => ?_, fun parent child parentOf => ?_⟩
    · have read := window (removalAtomFor source atom)
      have named := removalAtomOf_removalAtomFor source atom
      have layer : ((removal source).molecule.data.layers.atomLayer (removalAtomFor source atom)).1 =
          (source.molecule.data.layers.atomLayer atom).1 := by
        rw [removal_atomLayer_val, named]
      rw [layer, named] at read
      exact read
    · have parentOf' : (removal source).molecule.data.incidence.Parent
          (removalAtomFor source parent) (removalAtomFor source child) := by
        rw [removal_parent_iff, removalAtomOf_removalAtomFor, removalAtomOf_removalAtomFor]
        exact parentOf
      have read := order _ _ parentOf'
      rw [removalAtomOf_removalAtomFor, removalAtomOf_removalAtomFor] at read
      exact read
  · rintro ⟨window, order⟩
    exact ⟨fun atom => window (removalAtomOf source atom),
      fun parent child parentOf => order _ _ ((removal_parent_iff source parent child).mp parentOf)⟩

/-- The start time of a retained bottom end is the original one. -/
theorem removal_bottomEndStartTime (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (bottom : (removal source).molecule.data.incidence.BottomEnd) :
    definition73BottomEndStartTime (data := (removal source).molecule.data) lowest tau bottom =
      definition73BottomEndStartTime lowest tau (removalBottomEndOf source bottom) := by
  unfold definition73BottomEndStartTime LayerData.startLayerOfBottomEnd
  rw [removal_startLayer_val, removalLineOf_lineOfEdge, removalBottomEndOf_edge]

/-- The relaxed link product of `M°` at the pulled-back bottom phases is that of `M`. -/
theorem removal_linkValue (input : QualifiedSourceInput source .regular d epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    (removalInput input).linkValue
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          (removal source).molecule.wellFormed.lineEndWellFormed (removalInput input).labels d
          (definition73BottomEndPhaseRestriction
            ((canonicalComponentRestrictionRealization source.molecule.wellFormed
              (keptComponents source)).pullbackAllEdgeRealAssociatedState raw).1)) =
      input.linkValue
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          source.molecule.wellFormed.lineEndWellFormed input.labels d
          (definition73BottomEndPhaseRestriction raw.1)) := by
  let restriction := canonicalComponentRestrictionRealization source.molecule.wellFormed
    (keptComponents source)
  change (∏ link : (removal source).molecule.data.incidence.Link,
      Section10.initialLinkRelaxedFactor (input.initialLinks (removalLinkOf source link)) d epsilon
        (initialLinkDistance restriction.targetWellFormed Identity.equivFin
          (definition73NormalizedBottomEndConfiguration restriction.targetWellFormed.lineEndWellFormed
            Identity.equivFin (restriction.pullbackAllEdgeRealAssociatedState raw).1) link)) =
    ∏ link : source.molecule.data.incidence.Link,
      Section10.initialLinkRelaxedFactor (input.initialLinks link) d epsilon
        (initialLinkDistance restriction.sourceWellFormed input.labels
          (definition73NormalizedBottomEndConfiguration restriction.sourceWellFormed.lineEndWellFormed
            input.labels raw.1) link)
  refine Fintype.prod_bijective (removalLinkOf source) (removalLinkOf_bijective source) _ _ ?_
  intro link
  rw [restriction.initialLinkDistance_normalizedBottom_pullback input.labels Identity.equivFin raw
    link]
  rfl

variable (T : Finset source.molecule.data.incidence.MoleculeComponent)
  (hT : ∀ c, c ∈ T ↔ c ∉ keptComponents source)

include hT in
/-- The bottom weight of `M` is the bottom weight of `M°` at the canonical
pullback times one free-transported `|f^A((ℓ − 1)τ)|` per removed bottom end. -/
theorem bottomWeight_eq_removal_mul (input : QualifiedSourceInput source .regular d epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    input.bottomWeight (definition73BottomEndPhaseRestriction raw.1) =
      (removalInput input).bottomWeight (definition73BottomEndPhaseRestriction
          ((canonicalComponentRestrictionRealization source.molecule.wellFormed
            (keptComponents source)).pullbackAllEdgeRealAssociatedState raw).1) *
        ∏ e : (componentRestrictionData source.molecule.data source.molecule.wellFormed
            T).incidence.BottomEnd,
          |input.fA (topStartTime source input.tau)
            (Kinetic.freeTransport (topStartTime source input.tau : ℝ)
              (definition73BottomEndPhaseRestriction
                ((canonicalComponentRestrictionRealization source.molecule.wellFormed
                  T).pullbackAllEdgeRealAssociatedState raw).1 e))| := by
  have hKept : ∀ c, c ∈ T ↔ c ∉ keptComponents source := hT
  unfold QualifiedSourceInput.bottomWeight
  rw [removal_linkValue source input raw, mul_assoc]
  congr 1
  rw [prod_bottomEnd_compl source.molecule.data source.molecule.wellFormed (keptComponents source)
    T hKept]
  congr 1
  · refine Finset.prod_congr rfl fun bottom _ => ?_
    dsimp only [removalInput]
    rw [removal_bottomEndStartTime source input.lowest input.tau bottom]
    rfl
  · refine Finset.prod_congr rfl fun bottom _ => ?_
    rw [compl_bottomEndStartTime source T hT input.lowest input.tau bottom]
    rfl

include hT in
/-- **The pointwise removal factorization** of the qualified PLUS magnitude. -/
theorem originalPlusQ_eq_removal_mul (input : QualifiedSourceInput source .regular d epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw) =
      (removalInput input).originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            (removalInput input).full).symm
            ((canonicalComponentRestrictionRealization source.molecule.wellFormed
              (keptComponents source)).pullbackAllEdgeRealAssociatedState raw)) *
        ∏ e : (componentRestrictionData source.molecule.data source.molecule.wellFormed
            T).incidence.BottomEnd,
          |input.fA (topStartTime source input.tau)
            (Kinetic.freeTransport (topStartTime source input.tau : ℝ)
              (definition73BottomEndPhaseRestriction
                ((canonicalComponentRestrictionRealization source.molecule.wellFormed
                  T).pullbackAllEdgeRealAssociatedState raw).1 e))| := by
  rw [originalPlusQ_symm, originalPlusQ_symm, removal_gain_factor source d epsilon]
  by_cases inside : raw.2 ∈
      definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau
  · have insideKept : ((canonicalComponentRestrictionRealization source.molecule.wellFormed
        (keptComponents source)).pullbackAllEdgeRealAssociatedState raw).2 ∈
          definition73RealAssociatedTimeDomain (removal source).molecule.data.layers
            (removalInput input).tau :=
      (removal_timeDomain_iff source input.tau raw.2).mpr inside
    rw [ite_eq_left inside, ite_eq_left insideKept, mul_assoc]
    congr 1
    exact bottomWeight_eq_removal_mul source T hT input raw
  · have outsideKept : ((canonicalComponentRestrictionRealization source.molecule.wellFormed
        (keptComponents source)).pullbackAllEdgeRealAssociatedState raw).2 ∉
          definition73RealAssociatedTimeDomain (removal source).molecule.data.layers
            (removalInput input).tau :=
      fun insideKept => inside ((removal_timeDomain_iff source input.tau raw.2).mp insideKept)
    rw [ite_eq_right inside, ite_eq_right outsideKept, mul_zero, zero_mul]

end Pointwise

end

end Boltzmann.Estimates.Section15SuppliedClassRateRemoval
