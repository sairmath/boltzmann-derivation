module

public import Boltzmann.HardSphere.Section5ActualRegularPenroseGraphSum
public import Boltzmann.HardSphere.Section5TopologicalPenroseFactorRelabel
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# The complete regular graph sum under arbitrary root permutations

The original unordered possible-overlap graph is transported before any
Penrose selection. Root components, including their complete vertex sets,
are preserved. The actual BODY and interaction events use their existing
AE covariance. The original geometric component product has the same raw
fibers after physical relabeling; its existing null-image theorem carries
the weight identity to one output conull set before every input density.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal BigOperators

noncomputable section

variable {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
  (base : Definition55FullOneLayerCMolecule N ell)
  (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)

/-- The bijection on all original graph subsets. The ambient admissibility
threshold is zero: no displayed root is required to be fixed pointwise. -/
def actualRegularGraphRelabelEquiv :
    Finset (Definition510PossibleOverlap base) ≃
      Finset (Definition510PossibleOverlap
        (definition537RelabelFullOneLayerCMolecule admissible base)) :=
  (definition510PossibleOverlapRelabelEquiv admissible base).finsetCongr

private theorem overlap_endpoints (overlap : Definition510PossibleOverlap base) :
    definition510PossibleOverlapEndpoints
        (definition537RelabelFullOneLayerCMolecule admissible base)
        (definition510PossibleOverlapRelabelEquiv admissible base overlap) =
      definition510PossibleOverlapEndpoints base overlap := by
  unfold definition510PossibleOverlapEndpoints
  change Sym2.mk
    (base.1.data.incidence.moleculeComponentOfEdge
      (definition57CanonicalPairReorient
        (definition510BaseLabeledMolecule base) sigma overlap.1).1.1)
    (base.1.data.incidence.moleculeComponentOfEdge
      (definition57CanonicalPairReorient
        (definition510BaseLabeledMolecule base) sigma overlap.1).1.2) = _
  by_cases increasing : sigma ((definition510BaseLabeledMolecule base).labels
      (base.1.data.incidence.lineOfEdge overlap.firstEdge)) <
    sigma ((definition510BaseLabeledMolecule base).labels
      (base.1.data.incidence.lineOfEdge overlap.secondEdge))
  · rw [definition57CanonicalPairReorient_val_pos overlap.1 increasing]
    rfl
  · rw [definition57CanonicalPairReorient_val_neg overlap.1 increasing]
    exact Sym2.eq_swap

private def graphIso (s_le_N : s ≤ N)
    (G : Finset (Definition510PossibleOverlap base)) :
    FiniteUndirectedMultigraphIso
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G)
      ((definition510RootedTruncatedPenroseData
        (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).graphAt
          (actualRegularGraphRelabelEquiv base admissible G)) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := (definition510PossibleOverlapRelabelEquiv admissible base).subtypeEquiv
    (p := fun edge => edge ∈ G)
    (q := fun edge => edge ∈ actualRegularGraphRelabelEquiv base admissible G)
    (fun _ => (Finset.mem_map'
      (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding).symm)
  endpoints_map := by
    intro edge
    exact overlap_endpoints base admissible edge.1

variable (s_le_N : s ≤ N) (roots : Equiv.Perm (Definition510Root s))
  (rootMap : ∀ root, sigma root.1 = (roots root).1)

include rootMap in
private theorem rootCluster_relabel (root : Definition510Root s) :
    definition510RootCluster
        (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N (roots root) =
      definition510RootCluster base s_le_N root := by
  have line : definition510RootLine
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N (roots root) =
      definition510RootLine base s_le_N root := by
    apply (definition510BaseLineLabeling
      (definition537RelabelFullOneLayerCMolecule admissible base)).injective
    change ((definition537RelabelFullOneLayerCMolecule admissible base).1.particleLabel
      (definition510RootLine (definition537RelabelFullOneLayerCMolecule admissible base)
        s_le_N (roots root))).1 =
      sigma ((base.1.particleLabel (definition510RootLine base s_le_N root)).1)
    rw [definition510RootLine_particleLabel, definition510RootLine_particleLabel, rootMap]
  change base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed
    (definition510RootLine (definition537RelabelFullOneLayerCMolecule admissible base)
      s_le_N (roots root)) = _
  rw [line]
  rfl

include rootMap in
private theorem rootVertices_relabel (G : Finset (Definition510PossibleOverlap base))
    (root : Definition510Root s) :
    (definition510RootedTruncatedPenroseData
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).rootComponentVertices
        (actualRegularGraphRelabelEquiv base admissible G) (roots root) =
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices G root := by
  ext vertex
  have targetMember := (definition510RootedTruncatedPenroseData
    (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).mem_rootComponentVertices_iff
      (actualRegularGraphRelabelEquiv base admissible G) (roots root) vertex
  have sourceMember := (definition510RootedTruncatedPenroseData base s_le_N).mem_rootComponentVertices_iff
    G root (vertex : Definition510BaseCluster base)
  apply targetMember.trans
  apply Iff.trans _ sourceMember.symm
  change ((definition510RootedTruncatedPenroseData
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).graphAt
        (actualRegularGraphRelabelEquiv base admissible G)).SameComponent
      (definition510RootCluster
        (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N (roots root)) vertex ↔ _
  rw [rootCluster_relabel base admissible s_le_N roots rootMap]
  exact (graphIso base admissible s_le_N G).sameComponent_iff _ vertex

include rootMap in
/-- The entire original regular gate is preserved, with arbitrary root
order. This is a graph statement and assumes no forest-order condition. -/
theorem actualRegularGraphRelabel_small_iff (Lambda : ℕ)
    (G : Finset (Definition510PossibleOverlap base)) :
    (definition510RootedTruncatedPenroseData
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).AllRootComponentsSmall
        Lambda (actualRegularGraphRelabelEquiv base admissible G) ↔
      (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda G := by
  constructor
  · intro small root
    have size := small (roots root)
    rwa [rootVertices_relabel base admissible s_le_N roots rootMap] at size
  · intro small root
    obtain ⟨source, rfl⟩ := roots.surjective root
    rw [rootVertices_relabel base admissible s_le_N roots rootMap]
    exact small source

private theorem component_relabel
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) :
    (definition55CanonicalIndexedComponentFamily
      (definition537RelabelFullOneLayerCMolecule admissible base)).component index =
      definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm
        ((definition55CanonicalIndexedComponentFamily base).component index) :=
  canonicalComponentMolecule_relabel admissible base _

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)

include rootMap in
/-- The complete original regular graph weight is physically covariant.
Both BODY support and every original selected interaction remain present. -/
theorem ae_actualRegularPenroseGraphWeight_relabel :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N
          (fun label => initial (admissible.toParticleLabelPerm label)) =
        actualRegularPenroseGraphWeight
          (definition537RelabelFullOneLayerCMolecule admissible base)
          hd positive Lambda Gamma tau s_le_N initial := by
  filter_upwards [ae_actualTopologicalMoleculeEvent_relabel hd positive Lambda Gamma,
    ae_possibleOverlapInteraction_relabel hd positive Lambda Gamma] with initial bodies events
  have body : actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau
      (fun label => initial (admissible.toParticleLabelPerm label)) =
      actualCanonicalComponentIndicatorProduct
        (definition537RelabelFullOneLayerCMolecule admissible base)
        hd positive Lambda Gamma tau initial := by
    unfold actualCanonicalComponentIndicatorProduct
    apply Finset.prod_congr rfl
    intro index _
    rw [component_relabel base admissible index]
    exact congrArg (fun event : Prop => if event then (1 : ℝ) else 0)
      (propext (bodies admissible.toParticleLabelPerm ell
        ((definition55CanonicalIndexedComponentFamily base).component index) tau.1).symm)
  unfold actualRegularPenroseGraphWeight
  rw [body]
  congr 1
  apply Finset.sum_equiv (actualRegularGraphRelabelEquiv base admissible)
  · intro G
    simp only [definition510PossibleOverlapSet, Finset.mem_powerset, Finset.subset_univ]
  · intro G _
    have gate := actualRegularGraphRelabel_small_iff base admissible s_le_N roots rootMap Lambda G
    by_cases small : (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda G
    · rw [ite_eq_left small, ite_eq_left (gate.mpr small)]
      change (-1 : ℝ) ^ G.card * _ =
        (-1 : ℝ) ^ (G.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding).card *
          ∏ overlap ∈ G.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding,
            definition57PropositionIndicator
              (PossibleOverlapInteraction
                (definition537RelabelFullOneLayerCMolecule admissible base)
                hd positive Lambda Gamma tau.1 overlap initial)
      rw [Finset.card_map, Finset.prod_map]
      congr 1
      apply Finset.prod_congr rfl
      intro overlap _
      exact congrArg definition57PropositionIndicator
        (propext (events 0 ell sigma admissible base overlap tau.1))
    · rw [ite_eq_right small, ite_eq_right (mt gate.mp small)]

private theorem update_relabel (M : Definition53OneLayerCMolecule N ell)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) :
    componentGeometricUpdate hd positive tau
        (definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm M) query initial
        (admissible.toParticleLabelPerm label) =
      componentGeometricUpdate hd positive tau M query
        (fun label => initial (admissible.toParticleLabelPerm label)) label := by
  by_cases member : label ∈ M.particleSet
  · obtain ⟨line, equal⟩ := M.lineLabelEquiv.surjective ⟨label, member⟩
    have labelEq : M.particleLabel line = label := congrArg Subtype.val equal
    rw [← labelEq]
    change componentGeometricUpdate hd positive tau
        (definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm M) query initial
        ((definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm M).particleLabel line) = _
    rw [componentGeometricUpdate_line, componentGeometricUpdate_line]
    rfl
  · have absent : admissible.toParticleLabelPerm label ∉
        (definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm M).particleSet := by
      intro present
      obtain ⟨source, sourceMem, equal⟩ := Finset.mem_image.mp present
      exact member (admissible.toParticleLabelPerm.injective equal ▸ sourceMem)
    rw [componentGeometricUpdate_outside hd positive tau _ query initial _ absent,
      componentGeometricUpdate_outside hd positive tau M query _ label member]

private theorem product_relabel (query : ℝ≥0)
    (initial : Definition51FullConfiguration d N) :
    componentGeometricProductFlow hd positive tau
        (definition55CanonicalIndexedComponentFamily base) query
        (fun label => initial (admissible.toParticleLabelPerm label)) =
      fun label => componentGeometricProductFlow hd positive tau
        (definition55CanonicalIndexedComponentFamily
          (definition537RelabelFullOneLayerCMolecule admissible base)) query initial
        (admissible.toParticleLabelPerm label) := by
  funext label
  let family := definition55CanonicalIndexedComponentFamily base
  let target := definition55CanonicalIndexedComponentFamily
    (definition537RelabelFullOneLayerCMolecule admissible base)
  have covered : label ∈ Finset.univ.biUnion family.particleSubsets.subset := by
    rw [family.particleSubsets_cover]
    exact Finset.mem_univ _
  obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
  have component : target.componentAtFin index =
      definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm
        (family.componentAtFin index) := component_relabel base admissible _
  have targetMember : admissible.toParticleLabelPerm label ∈
      (target.componentAtFin index).particleSet := by
    rw [component]
    exact Finset.mem_image.mpr ⟨label, member, rfl⟩
  change componentGeometricProductFlow hd positive tau family query
      (fun label => initial (admissible.toParticleLabelPerm label)) label =
    componentGeometricProductFlow hd positive tau target query initial
      (admissible.toParticleLabelPerm label)
  rw [componentGeometricProductFlow_on hd positive tau family query _ index label member,
    componentGeometricProductFlow_on hd positive tau target query initial index _ targetMember,
    component]
  exact (update_relabel admissible hd positive tau (family.componentAtFin index) query initial label).symm

private def pullEquiv : Definition51FullConfiguration d N ≃ Definition51FullConfiguration d N :=
  Equiv.piCongrLeft (fun _ : Definition46ParticleLabel N => PhasePoint d)
    admissible.toParticleLabelPerm.symm

private theorem pullEquiv_apply (initial : Definition51FullConfiguration d N) :
    pullEquiv (d := d) admissible initial =
      fun label => initial (admissible.toParticleLabelPerm label) := by
  funext label
  simp only [pullEquiv, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]

include rootMap in
/-- ONE physical output conull set supports the complete regular graph
operator covariance before ALL signed source densities. The original raw
geometric fibers and the same regular gate are retained on both sides. -/
theorem ae_actualRegularPenroseGraphOperator_relabel :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal
          (componentGeometricProductFlow hd positive tau
            (definition55CanonicalIndexedComponentFamily base) tau.1)
          (fun initial => actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N initial *
            density initial) (fun label => output (admissible.toParticleLabelPerm label)) =
        phaseFiberSumReal
          (componentGeometricProductFlow hd positive tau
            (definition55CanonicalIndexedComponentFamily
              (definition537RelabelFullOneLayerCMolecule admissible base)) tau.1)
          (fun initial => actualRegularPenroseGraphWeight
              (definition537RelabelFullOneLayerCMolecule admissible base)
              hd positive Lambda Gamma tau s_le_N initial *
            density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  let source := componentGeometricProductFlow hd positive tau
    (definition55CanonicalIndexedComponentFamily base) tau.1
  let target := componentGeometricProductFlow hd positive tau
    (definition55CanonicalIndexedComponentFamily
      (definition537RelabelFullOneLayerCMolecule admissible base)) tau.1
  let P := pullEquiv (d := d) admissible
  have flows (initial : Definition51FullConfiguration d N) :
      source (P initial) = P (target initial) := by
    simpa only [P, pullEquiv_apply] using product_relabel base admissible hd positive tau tau.1 initial
  let good (initial : Definition51FullConfiguration d N) :=
    actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N (P initial) =
      actualRegularPenroseGraphWeight
        (definition537RelabelFullOneLayerCMolecule admissible base)
        hd positive Lambda Gamma tau s_le_N initial
  have inputAE : ∀ᵐ initial ∂volume, good initial := by
    simpa only [good, P, pullEquiv_apply] using
      ae_actualRegularPenroseGraphWeight_relabel base admissible s_le_N roots rootMap
        hd positive Lambda Gamma tau
  have null : volume {initial | ¬ good initial} = 0 := ae_iff.mp inputAE
  have imageNull : volume (target '' {initial | ¬ good initial}) = 0 :=
    volume_componentGeometricProduct_image_eq_zero hd positive tau
      (definition55CanonicalIndexedComponentFamily
        (definition537RelabelFullOneLayerCMolecule admissible base)) tau.1 _ null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro density
  let fiber : {initial // target initial = output} ≃
      {initial // source initial = P output} :=
    P.subtypeEquiv (p := fun initial => target initial = output)
      (q := fun initial => source initial = P output) (fun initial => by
        rw [flows initial]
        exact P.injective.eq_iff.symm)
  have reindex := fiber.tsum_eq (fun initial =>
    actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N initial.1 * density initial.1)
  have raw : phaseFiberSumReal source
      (fun initial => actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N initial *
        density initial) (P output) =
      phaseFiberSumReal target
        (fun initial => actualRegularPenroseGraphWeight
            (definition537RelabelFullOneLayerCMolecule admissible base)
            hd positive Lambda Gamma tau s_le_N initial * density (P initial)) output := by
    change (∑' initial : {initial // source initial = P output},
        actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N initial.1 * density initial.1) = _
    rw [← reindex]
    apply tsum_congr
    intro initial
    have supported : good initial.1 := by
      by_contra absent
      exact outside ⟨initial.1, absent, initial.2⟩
    change actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N (P initial.1) *
        density (P initial.1) = _
    rw [supported]
  simpa only [source, target, P, pullEquiv_apply] using raw

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

/-- The original root-component vertex reader, needed by the gate that every
base cluster is retained. It is the same graph transport as the regular gate. -/
theorem actualRegularGraphRelabel_rootVertices
    {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (s_le_N : s ≤ N) (roots : Equiv.Perm (Definition510Root s))
    (rootMap : ∀ root, sigma root.1 = (roots root).1)
    (G : Finset (Definition510PossibleOverlap base)) (root : Definition510Root s) :
    (definition510RootedTruncatedPenroseData
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).rootComponentVertices
        (actualRegularGraphRelabelEquiv base admissible G) (roots root) =
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices G root :=
  rootVertices_relabel base admissible s_le_N roots rootMap G root

end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Boltzmann.Molecule
open scoped NNReal

/-- The original complete component flow commutes with ambient relabeling.
This reader is used by the all-retained regular graph operator. -/
theorem actualRegularComponentProduct_relabel
    {N ell : ℕ} {sigma : Equiv.Perm ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (query : ℝ≥0)
    (initial : Definition51FullConfiguration d N) :
    componentGeometricProductFlow hd positive tau
        (definition55CanonicalIndexedComponentFamily base) query
        (fun label => initial (admissible.toParticleLabelPerm label)) =
      fun label => componentGeometricProductFlow hd positive tau
        (definition55CanonicalIndexedComponentFamily
          (definition537RelabelFullOneLayerCMolecule admissible base)) query initial
        (admissible.toParticleLabelPerm label) :=
  product_relabel base admissible hd positive tau query initial

end Boltzmann.HardSphere.Section5ActualAE.Topological
