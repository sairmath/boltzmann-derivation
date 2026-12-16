module

public import Boltzmann.HardSphere.ExactPenroseClusters
public import Boltzmann.HardSphere.RootedPenroseCreationTrace
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Component classification of realized Penrose creation traces

This file transfers the rooted graph classification in Proposition 5.10 to
the exact molecule produced by a certified O-creation trace.  Three exact
carrier identifications are composed:

* a trace identifies the target deleted-cluster graph with `Cl_F`;
* the connected components of the target deleted-cluster graph are exactly
  the complete molecule components;
* vertices of one graph component are exactly the deleted clusters contained
  in the corresponding complete molecule component.

Consequently the Case-1 and Case-2 cardinality statements are now the literal
Definition-5.7 component cluster counts of the realized full molecule `M_F`,
and its exact auxiliary graph is a forest.  This file does not identify the
full `M_F` with the retained molecule `M`: components containing no external
root must still be extracted at the molecule-carrier level before one may
assert Definition 5.7's every-component-contains-a-root condition.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- Rooted form of the carrier-exact trace graph isomorphism. -/
def deletedClusterGraphIsoRootedGraphAt
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    FiniteUndirectedMultigraphIso
      (target.data.incidence.deletedClusterGraph
        target.wellFormed.atomsHaveTwoBottomPorts)
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G) := by
  rw [← definition510PossibleOverlapGraphAt_eq_graphAt base s_le_N G]
  exact trace.deletedClusterGraphIsoGraphAt

/-- Complete target components correspond canonically to connected
components of the rooted static graph. -/
def targetComponentEquivRootedGraphComponent
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    Definition57ExactComponent target ≃
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G).Component :=
  target.wellFormed.deletedClusterGraphComponentEquivMoleculeComponent.symm.trans
    (trace.deletedClusterGraphIsoRootedGraphAt s_le_N).componentEquiv

/-- The literal number of exact deleted clusters in a target complete
component is the vertex count of its corresponding rooted graph component. -/
theorem targetComponentClusterNumber_eq_rootedGraphComponentCard
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (component : Definition57ExactComponent target) :
    definition57ExactComponentClusterNumber target component =
      (((definition510RootedTruncatedPenroseData base s_le_N).graphAt G)
        |>.componentVertices
          (trace.targetComponentEquivRootedGraphComponent
            s_le_N component)).card := by
  let auxiliaryComponent :=
    target.wellFormed.deletedClusterGraphComponentEquivMoleculeComponent.symm
      component
  have htarget :=
    target.wellFormed
      |>.deletedClusterGraph_componentVertices_card_eq_exactClusters_card
        auxiliaryComponent
  have hcomponent :
      target.wellFormed.deletedClusterGraphComponentEquivMoleculeComponent
          auxiliaryComponent = component := by
    exact target.wellFormed
      |>.deletedClusterGraphComponentEquivMoleculeComponent.apply_symm_apply
        component
  rw [hcomponent] at htarget
  have hstatic :=
    (trace.deletedClusterGraphIsoRootedGraphAt s_le_N)
      |>.componentVertices_card_eq auxiliaryComponent
  change (target.data.incidence.exactClustersInComponent component).card = _
  exact htarget.symm.trans hstatic

/-- Every selected trace target has the exact Definition-5.7 auxiliary
cluster-graph forest property. -/
theorem targetExactClusterGraphIsForest_of_selectionForest
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) (Lambda : ℕ)
    (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (hG : G = F.1) :
    Definition57ExactClusterGraphIsForest target := by
  subst G
  exact (trace.deletedClusterGraph_isForest_iff_rootedGraphAt s_le_N).mpr
    ((definition510RootedTruncatedPenroseCertificate
      base s_le_N Lambda two_le_Lambda).output_forest F)

end Definition510CreationTrace

/-! ## Source Case-1 and Case-2 component bounds -/

namespace Definition510SelectionForest

variable {N ell s : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N} {Lambda : ℕ}
  (F : Definition510SelectionForest base s_le_N Lambda)
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}

/-- Case 1 transferred to the realized full molecule `M_F`: every complete
component contains fewer than `Lambda` exact deleted clusters. -/
theorem targetComponentClusterNumber_lt_case1
    (two_le_Lambda : 2 ≤ Lambda)
    (hall : (definition510RootedTruncatedPenroseData base s_le_N)
      |>.AllRootComponentsSmall Lambda F.1)
    (trace : Definition510CreationTrace base F.1 schedule target)
    (component : Definition57ExactComponent target) :
    definition57ExactComponentClusterNumber target component < Lambda := by
  rw [trace.targetComponentClusterNumber_eq_rootedGraphComponentCard s_le_N]
  exact definition510Case1ComponentClusterCount_lt
    base s_le_N Lambda two_le_Lambda F hall
      (trace.targetComponentEquivRootedGraphComponent s_le_N component)

/-- Case 2 transferred to the realized full molecule `M_F`: every complete
component contains at most `Lambda` exact deleted clusters. -/
theorem targetComponentClusterNumber_le_case2
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    (trace : Definition510CreationTrace base F.1 schedule target)
    (component : Definition57ExactComponent target) :
    definition57ExactComponentClusterNumber target component ≤ Lambda := by
  rw [trace.targetComponentClusterNumber_eq_rootedGraphComponentCard s_le_N]
  exact definition510Case2ComponentClusterCount_le
    base s_le_N Lambda F boundary
      (trace.targetComponentEquivRootedGraphComponent s_le_N component)

/-- Case 2 transferred to the realized full molecule `M_F`: exactly one
complete component contains `Lambda` exact deleted clusters. -/
theorem existsUnique_targetComponentClusterNumber_eq_case2
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    (trace : Definition510CreationTrace base F.1 schedule target) :
    ∃! component : Definition57ExactComponent target,
      definition57ExactComponentClusterNumber target component = Lambda := by
  let componentEquiv :=
    trace.targetComponentEquivRootedGraphComponent s_le_N
  rcases definition510Case2ExistsUniqueSaturatedComponent
      base s_le_N Lambda F boundary with
    ⟨graphComponent, hgraphCard, hgraphUnique⟩
  refine ⟨componentEquiv.symm graphComponent, ?_, ?_⟩
  · change definition57ExactComponentClusterNumber target
      (componentEquiv.symm graphComponent) = Lambda
    rw [trace.targetComponentClusterNumber_eq_rootedGraphComponentCard
      s_le_N]
    simpa [componentEquiv] using hgraphCard
  · intro component hcomponent
    apply componentEquiv.injective
    have hcard :
        (((definition510RootedTruncatedPenroseData base s_le_N).graphAt F.1)
          |>.componentVertices (componentEquiv component)).card = Lambda := by
      rw [← trace.targetComponentClusterNumber_eq_rootedGraphComponentCard
        s_le_N component]
      exact hcomponent
    have heq := hgraphUnique (componentEquiv component) hcard
    simpa [componentEquiv] using heq

/-- Every realized selection output satisfies the exact component-size
alternative used for the regular/error split in Proposition 5.10. -/
theorem targetComponentClassification
    (two_le_Lambda : 2 ≤ Lambda)
    (trace : Definition510CreationTrace base F.1 schedule target) :
    (∀ component : Definition57ExactComponent target,
      definition57ExactComponentClusterNumber target component < Lambda) ∨
      ((∀ component : Definition57ExactComponent target,
        definition57ExactComponentClusterNumber target component ≤ Lambda) ∧
        ∃! component : Definition57ExactComponent target,
          definition57ExactComponentClusterNumber target component = Lambda) := by
  generalize hregime :
    definition510SelectionForestRegime base s_le_N Lambda
      two_le_Lambda F = regime
  cases regime with
  | case1 hall =>
      left
      exact fun component => F.targetComponentClusterNumber_lt_case1
        two_le_Lambda hall trace component
  | case2 boundary =>
      right
      exact ⟨fun component => F.targetComponentClusterNumber_le_case2
        boundary trace component,
        F.existsUnique_targetComponentClusterNumber_eq_case2 boundary trace⟩

end Definition510SelectionForest

end

end Boltzmann.HardSphere
