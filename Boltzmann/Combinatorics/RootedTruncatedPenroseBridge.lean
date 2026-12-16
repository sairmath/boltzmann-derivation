module

public import Boltzmann.Combinatorics.PenroseExpansion
public import Boltzmann.Combinatorics.RootedTruncatedPenroseFiberReverse
public import Boltzmann.Combinatorics.RootedTruncatedPenroseReverse

/-!
# Bridge from the rooted construction to the Penrose expansion

This file fixes the Penrose map to be the concrete rooted and truncated
selection from proof part 4 of Proposition 5.10.  It isolates the remaining
proof obligations for the source algorithm: its output forest, its
forbidden-set regime, and the interval-fiber equivalence (5.20).  From those
specific obligations it constructs the generic finite
`PenroseMapSpecification` and obtains equation (5.23).

In particular, this bridge does not accept an arbitrary map `pi`: its map is
definitionally `RootedTruncatedPenroseData.selection`.
-/

@[expose] public section

namespace Boltzmann.Combinatorics

universe uCluster uEdge uRoot

namespace RootedTruncatedPenroseData

variable {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
  [LinearOrder Edge] [LinearOrder Root]

noncomputable section

/-- Literal range of the rooted selection on subsets of the possible
O-atom set `E`. -/
def selectionRange
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) : Finset (Finset Edge) :=
  E.powerset.image (data.selection Lambda)

/-- One selected forest in the literal range. -/
abbrev SelectionForest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) :=
  {F : Finset Edge // F ∈ data.selectionRange Lambda E}

/-- The range is nonempty because the empty possible-overlap set is in
`2^E`. -/
theorem selectionRange_nonempty
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) :
    (data.selectionRange Lambda E).Nonempty := by
  classical
  refine ⟨data.selection Lambda ∅, ?_⟩
  exact Finset.mem_image.mpr
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset E), rfl⟩

/-- A harmless output used only when the totalized map is evaluated outside
`2^E`.  All paper equations quantify over `G subset E`, so this branch never
enters a source-facing theorem. -/
def defaultSelectionForest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) :
    data.SelectionForest Lambda E := by
  classical
  exact ⟨data.selection Lambda ∅,
    Finset.mem_image.mpr
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset E), rfl⟩⟩

/-- The total Penrose map whose in-domain value is the concrete rooted
selection. -/
def rootedPi
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) (G : Finset Edge) :
    data.SelectionForest Lambda E := by
  classical
  exact if hG : G ∈ E.powerset then
    ⟨data.selection Lambda G,
      Finset.mem_image.mpr ⟨G, hG, rfl⟩⟩
  else data.defaultSelectionForest Lambda E

/-- On the paper domain `G subset E`, `rootedPi` is definitionally the
selection constructed from graph distances and the fixed edge order. -/
theorem rootedPi_val_of_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) {G : Finset Edge}
    (hG : G ∈ E.powerset) :
    (data.rootedPi Lambda E G).1 = data.selection Lambda G := by
  classical
  simp [rootedPi, hG]

/-- The page-47 forbidden regime of a forest in the literal selection range.
It is constructed from any range witness; no regime hypothesis is stored in
the later certificate. -/
def selectionForestRegime
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) (htwo : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E) :
    ForbiddenRegime data Lambda F.1 := by
  classical
  let witness := Finset.mem_image.mp F.2
  let G := Classical.choose witness
  have hselection := (Classical.choose_spec witness).2
  have regime := data.forbiddenRegime_selection Lambda G htwo
  rw [hselection] at regime
  exact regime

/-- Equation (5.20) for the exact forbidden regime attached to any forest in
the literal range of the rooted selection.  Both directions are theorems of
the six page-47 clauses; no fiber equivalence is supplied as certificate
data. -/
theorem equation520_selectionForestRegime
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) (htwo : 2 ≤ Lambda)
    (G : Finset Edge) (hG : G ∈ E.powerset)
    (F : data.SelectionForest Lambda E) :
    data.selection Lambda G = F.1 ↔
      F.1 ⊆ G ∧ Disjoint
        (data.forbiddenSet E
          (data.selectionForestRegime Lambda E htwo F)) G := by
  classical
  rcases Finset.mem_image.mp F.2 with ⟨H, _, houtput⟩
  have hGE : G ⊆ E := Finset.mem_powerset.mp hG
  generalize hregime :
    data.selectionForestRegime Lambda E htwo F = regime
  cases regime with
  | case1 hall =>
      exact data.selection_eq_iff_named_subset_disjoint_forbiddenSet_case1
        Lambda E H G F.1 (le_trans (by omega) htwo) hGE houtput hall
  | case2 boundary =>
      exact data.selection_eq_iff_named_subset_disjoint_forbiddenSet_case2
        Lambda E H G F.1 houtput boundary hGE

/-- The numerical capacity condition used by the page-47 Case-2 last-edge
description.  The forest theorem, forbidden-set regime, disjointness, and
equation (5.20) are all proved from the concrete construction and are not
fields of this structure. -/
structure RootedTruncatedPenroseCertificate
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) where
  two_le_Lambda : 2 ≤ Lambda

namespace RootedTruncatedPenroseCertificate

/-- The exact forbidden regime constructed for one range forest. -/
abbrev regime
    {data : RootedTruncatedPenroseData Cluster Edge Root}
    {Lambda : ℕ} {E : Finset Edge}
    (certificate : RootedTruncatedPenroseCertificate data Lambda)
    (F : data.SelectionForest Lambda E) :
    ForbiddenRegime data Lambda F.1 :=
  data.selectionForestRegime Lambda E certificate.two_le_Lambda F

/-- The explicit edge/component accounting carried by the construction makes
every literal selected output a multigraph forest. -/
theorem output_forest
    {data : RootedTruncatedPenroseData Cluster Edge Root}
    {Lambda : ℕ} {E : Finset Edge}
    (_certificate : RootedTruncatedPenroseCertificate data Lambda)
    (F : data.SelectionForest Lambda E) :
    (data.graphAt F.1).IsForest := by
  classical
  rcases Finset.mem_image.mp F.2 with ⟨G, _, hselection⟩
  rw [← hselection]
  exact data.selection_isForest Lambda G

/-- Every forest in the literal range is a subset of `E`. -/
theorem selected_subset
    {data : RootedTruncatedPenroseData Cluster Edge Root}
    {Lambda : ℕ} {E : Finset Edge}
    (_certificate : RootedTruncatedPenroseCertificate data Lambda)
    (F : data.SelectionForest Lambda E) : F.1 ⊆ E := by
  classical
  rcases Finset.mem_image.mp F.2 with ⟨G, hG, hselection⟩
  rw [← hselection]
  exact (data.selection_subset Lambda G).trans
    (Finset.mem_powerset.mp hG)

/-- A selected forest and its forbidden set are disjoint by the direct
page-47 clause analysis, independently of the fiber equivalence (5.20). -/
theorem selected_disjoint_forbidden
    {data : RootedTruncatedPenroseData Cluster Edge Root}
    {Lambda : ℕ} {E : Finset Edge}
    (certificate : RootedTruncatedPenroseCertificate data Lambda)
    (F : data.SelectionForest Lambda E) :
    Disjoint F.1 (data.forbiddenSet E (certificate.regime F)) := by
  exact data.disjoint_forbiddenSet E (certificate.regime F)

/-- The exact rooted construction instantiates the finite Penrose-map
interface used in equations (5.20)--(5.23). -/
def toPenroseMapSpecification
    {data : RootedTruncatedPenroseData Cluster Edge Root}
    {Lambda : ℕ} {E : Finset Edge}
    (certificate : RootedTruncatedPenroseCertificate data Lambda) :
    PenroseMapSpecification E (data.SelectionForest Lambda E) where
  pi := data.rootedPi Lambda E
  selected := fun F ↦ F.1
  forbidden := fun F ↦ data.forbiddenSet E (certificate.regime F)
  selected_subset := fun F _ ↦ certificate.selected_subset F
  selected_disjoint_forbidden := fun F _ ↦
    certificate.selected_disjoint_forbidden F
  equation520 := by
    intro G hG F _
    rw [← data.equation520_selectionForestRegime
      Lambda E certificate.two_le_Lambda G hG F]
    constructor
    · intro hpi
      exact (rootedPi_val_of_mem data Lambda E hG).symm.trans
        (Subtype.ext_iff.mp hpi)
    · intro hselection
      apply Subtype.ext
      exact (rootedPi_val_of_mem data Lambda E hG).trans
        hselection

/-- Equation (5.23) for the concrete rooted and truncated Penrose map.  Its
only explicit construction input is the numerical condition needed to name
the Case-2 last selected edge. -/
theorem equation523_rootedTruncatedPenroseExpansion
    {R : Type*} [CommRing R]
    {data : RootedTruncatedPenroseData Cluster Edge Root}
    {Lambda : ℕ} {E : Finset Edge}
    (certificate : RootedTruncatedPenroseCertificate data Lambda)
    (event : Edge → R) :
    (∏ edge ∈ E, (1 - event edge)) =
      ∑ F ∈ (certificate.toPenroseMapSpecification.range E),
        (((-1 : R) ^ F.1.card * ∏ edge ∈ F.1, event edge) *
          ∏ edge ∈ penroseAllowedSet E F.1
            (data.forbiddenSet E (certificate.regime F)),
              (1 - event edge)) := by
  exact PenroseMapSpecification.equation523_groupedPenroseExpansion
    E certificate.toPenroseMapSpecification event

end RootedTruncatedPenroseCertificate

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
