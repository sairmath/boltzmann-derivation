module

public import Boltzmann.HardSphere.Section5PenroseRelabelOrder
public import Boltzmann.Combinatorics.RootedPenroseComponentOrder
public import Boltzmann.Combinatorics.RootedPenroseCarrierChosenRegime

/-!
# Actual regular Penrose forests and allowed sets under physical relabeling

Source: Proposition 5.10, proof part 2(3) and part 4, pages 43 and 46--47.
The target is the ORIGINAL selection algorithm on the physically relabeled
base. A temporary pulled-back order permits reuse of the existing carrier
renaming theorems. The proved component-order locality then compares that
order with the original source order; no global order condition is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

variable {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
  (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
  (admissible : Definition537AmbientNormalizationPermutation N s sigma)

private abbrev relabelOrder : LinearOrder (Definition510PossibleOverlap base) :=
  LinearOrder.lift' (definition510PossibleOverlapRelabelEquiv admissible base)
    (definition510PossibleOverlapRelabelEquiv admissible base).injective

private def relabelCarrierIso :
    letI := relabelOrder base admissible
    RootedTruncatedPenroseData.CarrierIso
      (definition510RootedTruncatedPenroseData base s_le_N)
      (definition510RootedTruncatedPenroseData
        (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N) := by
  letI := relabelOrder base admissible
  refine {
    vertexEquiv := Equiv.refl _
    edgeOrderIso := {
      toEquiv := definition510PossibleOverlapRelabelEquiv admissible base
      map_rel_iff' := Iff.rfl }
    rootOrderIso := OrderIso.refl _
    endpoints_map := ?_
    rootCluster_map := ?_ }
  · intro overlap
    change definition510PossibleOverlapEndpoints
      (definition537RelabelFullOneLayerCMolecule admissible base)
      (definition510PossibleOverlapRelabelEquiv admissible base overlap) =
        definition510PossibleOverlapEndpoints base overlap
    unfold definition510PossibleOverlapEndpoints
    change Sym2.mk
      (base.1.data.incidence.moleculeComponentOfEdge
        (definition57CanonicalPairReorient (definition510BaseLabeledMolecule base) sigma overlap.1).1.1)
      (base.1.data.incidence.moleculeComponentOfEdge
        (definition57CanonicalPairReorient (definition510BaseLabeledMolecule base) sigma overlap.1).1.2) = _
    by_cases increasing : sigma ((definition510BaseLabeledMolecule base).labels
        (base.1.data.incidence.lineOfEdge overlap.firstEdge)) <
      sigma ((definition510BaseLabeledMolecule base).labels
        (base.1.data.incidence.lineOfEdge overlap.secondEdge))
    · rw [definition57CanonicalPairReorient_val_pos overlap.1 increasing]
      rfl
    · rw [definition57CanonicalPairReorient_val_neg overlap.1 increasing]
      exact Sym2.eq_swap
  · intro root
    have line : definition510RootLine
        (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N root =
        definition510RootLine base s_le_N root := by
      apply (definition510BaseLineLabeling
        (definition537RelabelFullOneLayerCMolecule admissible base)).injective
      change ((definition537RelabelFullOneLayerCMolecule admissible base).1.particleLabel
        (definition510RootLine (definition537RelabelFullOneLayerCMolecule admissible base)
          s_le_N root)).1 = sigma ((base.1.particleLabel (definition510RootLine base s_le_N root)).1)
      rw [definition510RootLine_particleLabel, definition510RootLine_particleLabel,
        admissible.fixes_root root.1 root.2]
    change base.1.data.incidence.moleculeComponentOfLine
      base.1.wellFormed.lineEndWellFormed
      (definition510RootLine (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N root) = _
    rw [line]
    rfl

variable {Lambda : ℕ} (two : 2 ≤ Lambda)
  (F : Definition510SelectionForest base s_le_N Lambda)
  (small : (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda F.1)
  (preserving : Definition510RootedComponentLabelOrderPreserving (sigma := sigma) base s_le_N F.1)

include two small preserving

private theorem relabel_selection_fixed :
    (definition510RootedTruncatedPenroseData
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).selection Lambda
      (F.1.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding) =
        F.1.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding := by
  let source := definition510RootedTruncatedPenroseData base s_le_N
  have fixed := source.selection_selectionForest_eq Lambda (definition510PossibleOverlapSet base) two F
  have changed := source.selection_case1_eq_of_componentOrder F.1
    (definition510PossibleOverlapLinearOrder base) (relabelOrder base admissible)
    (fun root first second hi hj =>
      (definition510PossibleOverlapRelabel_lt_iff_of_componentOrder
        base s_le_N F.1 admissible preserving root first second hi hj).symm) small
  letI := relabelOrder base admissible
  calc
    _ = (source.selection Lambda F.1).map
        (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding :=
      (relabelCarrierIso base s_le_N admissible).selection_eq_map Lambda F.1
    _ = _ := congrArg
      (fun edges => edges.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding)
      (changed.symm.trans fixed)

/-- Construct an ACTUAL target selection-range forest with exactly the
physically relabeled original edges. The target range witness is that same
mapped forest, whose selection fixed-point law is proved above. -/
def definition510RelabelRegularSelectionForest :
    Definition510SelectionForest
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N Lambda := by
  classical
  refine ⟨F.1.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨F.1.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding,
    Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
  exact relabel_selection_fixed base s_le_N admissible two F small preserving

/-- The constructed range witness retains the original overlap identities. -/
@[simp] theorem definition510RelabelRegularSelectionForest_val :
    (definition510RelabelRegularSelectionForest base s_le_N admissible two F small preserving).1 =
      F.1.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding := rfl

/-- Regularity remains the original strict component-size condition with
the same capacity, derived through the existing graph carrier theorem. -/
theorem definition510RelabelRegularSelectionForest_small :
    (definition510RootedTruncatedPenroseData
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).AllRootComponentsSmall Lambda
      (definition510RelabelRegularSelectionForest base s_le_N admissible two F small preserving).1 := by
  letI := relabelOrder base admissible
  exact ((relabelCarrierIso base s_le_N admissible).allRootComponentsSmall_iff Lambda F.1).mpr small

/-- The ORIGINAL target AL is exactly the image of the original source
AL. Both regimes are independently chosen by the existing definitions;
their equality with Case 1 follows from proved original-size regularity. -/
theorem definition510PenroseAllowedSet_relabel_regular :
    definition510PenroseAllowedSet (definition537RelabelFullOneLayerCMolecule admissible base)
      s_le_N Lambda two
      (definition510RelabelRegularSelectionForest base s_le_N admissible two F small preserving) =
    (definition510PenroseAllowedSet base s_le_N Lambda two F).map
      (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding := by
  let source := definition510RootedTruncatedPenroseData base s_le_N
  have changed := source.forbiddenSet_case1_eq_of_componentOrder F.1
    (definition510PossibleOverlapLinearOrder base) (relabelOrder base admissible)
    (fun root first second hi hj =>
      (definition510PossibleOverlapRelabel_lt_iff_of_componentOrder
        base s_le_N F.1 admissible preserving root first second hi hj).symm)
    (definition510PossibleOverlapSet base) small
  unfold definition510PenroseAllowedSet
  rw [definition510SelectionForestRegime_eq_case1 _ _ _ _ _
      (definition510RelabelRegularSelectionForest_small base s_le_N admissible two F small preserving),
    definition510SelectionForestRegime_eq_case1 _ _ _ _ _ small]
  letI := relabelOrder base admissible
  let iso := relabelCarrierIso base s_le_N admissible
  have mappedAll : iso.mapEdges (definition510PossibleOverlapSet base) =
      definition510PossibleOverlapSet (definition537RelabelFullOneLayerCMolecule admissible base) :=
    Finset.map_univ_equiv (definition510PossibleOverlapRelabelEquiv admissible base)
  have natural := iso.penroseAllowedSet_eq_map (definition510PossibleOverlapSet base) (.case1 small)
  rw [mappedAll] at natural
  rw [← changed] at natural
  convert natural using 1 <;> congr 1
  · exact Subsingleton.elim _ _
  · congr 1
    exact Subsingleton.elim _ _

/-- The original AL-prime is transported after removing the actual
discarded-internal set. No local-set or factor correspondence is assumed. -/
theorem definition510PenroseAllowedPrime_relabel_regular :
    definition510PenroseAllowedPrime (definition537RelabelFullOneLayerCMolecule admissible base)
      s_le_N Lambda two
      (definition510RelabelRegularSelectionForest base s_le_N admissible two F small preserving) =
    (definition510PenroseAllowedPrime base s_le_N Lambda two F).map
      (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding := by
  let source := definition510RootedTruncatedPenroseData base s_le_N
  have changed := source.forbiddenSet_case1_eq_of_componentOrder F.1
    (definition510PossibleOverlapLinearOrder base) (relabelOrder base admissible)
    (fun root first second hi hj =>
      (definition510PossibleOverlapRelabel_lt_iff_of_componentOrder
        base s_le_N F.1 admissible preserving root first second hi hj).symm)
    (definition510PossibleOverlapSet base) small
  unfold definition510PenroseAllowedPrime
  rw [definition510SelectionForestRegime_eq_case1 _ _ _ _ _
      (definition510RelabelRegularSelectionForest_small base s_le_N admissible two F small preserving),
    definition510SelectionForestRegime_eq_case1 _ _ _ _ _ small]
  letI := relabelOrder base admissible
  let iso := relabelCarrierIso base s_le_N admissible
  have mappedAll : iso.mapEdges (definition510PossibleOverlapSet base) =
      definition510PossibleOverlapSet (definition537RelabelFullOneLayerCMolecule admissible base) :=
    Finset.map_univ_equiv (definition510PossibleOverlapRelabelEquiv admissible base)
  have natural := iso.penroseAllowedPrime_eq_map (definition510PossibleOverlapSet base) (.case1 small)
  rw [mappedAll] at natural
  rw [← changed] at natural
  convert natural using 1 <;> congr 1
  · exact Subsingleton.elim _ _
  · congr 1
    exact Subsingleton.elim _ _

end

end Boltzmann.HardSphere
