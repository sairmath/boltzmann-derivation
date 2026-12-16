module

public import Boltzmann.Molecule.InitialLinkFactor
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Conditional simple-edge carrier for initial links

Equation (5.77) prints a carrier `E` using pairs `(p,p')` with `p != p'`,
without specifying whether those pairs are ordered or unordered.  The existing
initial-link implementation instead uses unordered `Sym2` endpoint pairs and
permits diagonal pairs at the representation level.  This module supplies an
explicit implementation bridge to a simple-graph carrier and exposes the
exact diagonal-exclusion condition under which no pair is discarded.

This is only a conditional carrier bridge.  It neither decides the paper's
ordered/unordered convention nor identifies the resulting graph with the
Penrose carrier `E` in equation (5.77).  In particular, it proves no
diagonal-freeness of the source data, forest or acyclicity property,
no-isolated-vertex condition, or resolution of the singleton case.
-/

@[expose] public section

namespace Boltzmann.Molecule

open scoped BigOperators

noncomputable section

set_option autoImplicit false

namespace InitialLinkData

/-- Unordered implementation edges with the diagonal excluded explicitly. -/
abbrev DistinctEdge (V : Type*) := {edge : Sym2 V // ¬ edge.IsDiag}

/-- The explicit distinct-edge carrier is exactly the edge subtype of the
complete simple graph.  This is an implementation equivalence, not an
identification with the paper's equation-(5.77) carrier. -/
def distinctEdgeEquivCompleteGraphEdgeSet (V : Type*) :
    DistinctEdge V ≃ (⊤ : SimpleGraph V).edgeSet where
  toFun edge := ⟨edge.1, by
    rw [SimpleGraph.edgeSet_top]
    simpa only [Set.mem_compl_iff, Sym2.mem_diagSet] using edge.2⟩
  invFun edge :=
    ⟨edge.1, (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet edge.2⟩
  left_inv edge := rfl
  right_inv edge := rfl

/-- The simple graph obtained from the extensional initial-link endpoint
pairs.  `SimpleGraph.fromEdgeSet` discards diagonal pairs, so recovering the
source pair set requires the condition in the following theorem. -/
def simpleGraph {M : RawIncidence} (links : InitialLinkData M) :
    SimpleGraph M.BottomEnd :=
  SimpleGraph.fromEdgeSet (links.linkPairFinset : Set (Sym2 M.BottomEnd))

/-- The extracted simple graph has exactly the original endpoint-pair set if
and only if every presented initial-link pair is non-diagonal.  The theorem
exposes rather than proves that source condition. -/
theorem simpleGraph_edgeSet_eq_linkPairFinset_iff
    {M : RawIncidence} (links : InitialLinkData M) :
    links.simpleGraph.edgeSet =
        (links.linkPairFinset : Set (Sym2 M.BottomEnd)) ↔
      ∀ link : M.Link, ¬ (links.linkEnds link).IsDiag := by
  constructor
  · intro heq link hdiag
    have hpair : links.linkEnds link ∈ links.linkPairFinset := by
      exact (mem_linkPairFinset links (links.linkEnds link)).mpr ⟨link, rfl⟩
    have hedge : links.linkEnds link ∈ links.simpleGraph.edgeSet := by
      rw [heq]
      exact hpair
    exact (links.simpleGraph.not_isDiag_of_mem_edgeSet hedge) hdiag
  · intro hdiagonal
    apply Set.ext
    intro edge
    rw [simpleGraph, SimpleGraph.edgeSet_fromEdgeSet]
    change edge ∈
        ((links.linkPairFinset : Set (Sym2 M.BottomEnd)) \ Sym2.diagSet) ↔
      edge ∈ links.linkPairFinset
    constructor
    · exact fun hedge => hedge.1
    · intro hedge
      refine ⟨hedge, ?_⟩
      rw [Sym2.mem_diagSet]
      rcases (mem_linkPairFinset links edge).mp hedge with ⟨link, rfl⟩
      exact hdiagonal link

/-- Existing well-formedness identifies link identities exactly with the
finite subtype of unordered endpoint pairs that they present.  This image
equivalence itself does not assert that the pairs are non-diagonal. -/
noncomputable def WellFormed.linkEquivLinkPairFinset
    {M : RawIncidence} {links : InitialLinkData M} {layers : LayerData M}
    (h : links.WellFormed layers) :
    M.Link ≃ links.linkPairFinset :=
  Equiv.ofBijective
    (fun link : M.Link =>
      ⟨links.linkEnds link,
        (mem_linkPairFinset links (links.linkEnds link)).mpr ⟨link, rfl⟩⟩)
    ⟨fun _ _ heq => h.linkEnds_injective (congrArg Subtype.val heq),
      fun edge => by
        rcases (mem_linkPairFinset links edge.1).mp edge.2 with
          ⟨link, hlink⟩
        exact ⟨link, Subtype.ext hlink⟩⟩

private theorem WellFormed.prod_linkFinset_eq_prod_linkPairFinsetSubtype
    {M : RawIncidence} {links : InitialLinkData M} {layers : LayerData M}
    (h : links.WellFormed layers)
    {R : Type*} [CommMonoid R] (contribution : M.Link → R) :
    (∏ link ∈ M.linkFinset, contribution link) =
      ∏ edge : links.linkPairFinset,
        contribution (h.linkEquivLinkPairFinset.symm edge) := by
  rw [RawIncidence.linkFinset]
  exact Fintype.prod_equiv h.linkEquivLinkPairFinset contribution
    (fun edge => contribution (h.linkEquivLinkPairFinset.symm edge))
    (fun link => by simp)

/-- The selected initial-link factor can be reindexed over the exact finite
subtype of presented unordered endpoint pairs.  The boundary choice remains
attached to the unique link identity represented by each pair. -/
theorem initialLinkFactor_eq_prod_linkPairFinsetSubtype
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    initialLinkFactor wellFormed labels boundary epsilon z =
      ∏ edge : data.links.linkPairFinset,
        initialLinkSingleFactor wellFormed labels
          (boundary
            (wellFormed.initialLinkWellFormed.linkEquivLinkPairFinset.symm edge))
          epsilon z
          (wellFormed.initialLinkWellFormed.linkEquivLinkPairFinset.symm edge) := by
  unfold initialLinkFactor
  exact wellFormed.initialLinkWellFormed
    |>.prod_linkFinset_eq_prod_linkPairFinsetSubtype
      (fun link => initialLinkSingleFactor wellFormed labels (boundary link)
        epsilon z link)

end InitialLinkData

end

end Boltzmann.Molecule
