module

public import Boltzmann.Molecule.Section10.InitialLinkPathProduct
public import Boltzmann.Molecule.Section10.InitialLinkBottomReaders

/-!
# Original and replacement initial-link factors on physical configurations

Locked source: arXiv:2408.07818v3, equations (5.72), (10.1)--(10.2),
printed pages 54 and 95--96. Old products retain each literal original
identity and boundary choice. New products read the actual original bottom
ends of each new supported pair in the same normalized configuration.
No equivalence between the old and new edge sets is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-- Positions on precisely the original initial-link support, read from the
unchanged normalized physical configuration. -/
def initialLinkSupportPosition (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling M.data.incidence) {d : ℕ}
    (z : Boltzmann.Configuration d M.data.incidence.lineCount)
    (vertex : Equation571InitialVertex (initialLinkLabelSet M)) : Boltzmann.Position d :=
  Boltzmann.position (z (labels (initialLinkReplacementLineEmbedding M lowest vertex)))

/-- Unordered supported-pair distances agree with the original physical
particle-line reader, without choosing an endpoint orientation. -/
theorem initialLinkSupportPosition_pairDistance
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling M.data.incidence) {d : ℕ}
    (z : Boltzmann.Configuration d M.data.incidence.lineCount)
    (pair : Sym2 (Equation571InitialVertex (initialLinkLabelSet M))) :
    initialLinkPairDistance (initialLinkSupportPosition M lowest labels z) pair =
      particleLinePairDistance labels.toLineLabeling z
        (Sym2.map (initialLinkReplacementLineEmbedding M lowest) pair) := by
  induction pair using Sym2.inductionOn with
  | _ first second => rfl

/-- The original complete factor, reindexed by the exact canonical old pair
carrier. Boundary choices are transported along the actual old-link bijection. -/
theorem initialLinkFactor_eq_exactSupport_product
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    {d : ℕ} (epsilon : ℝ)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    initialLinkFactor M.wellFormed labels boundary epsilon z =
      ∏ edge : {pair // pair ∈ equation571CanonicalInitialLinkPairs M},
        initialLinkDistanceFactor
          (boundary ((equation571RawLinkEquivCanonicalInitialPair M).symm edge)) d epsilon
          (initialLinkPairDistance (initialLinkSupportPosition M lowest labels z) edge.1) := by
  classical
  unfold initialLinkFactor RawIncidence.linkFinset
  apply Fintype.prod_equiv (equation571RawLinkEquivCanonicalInitialPair M)
  intro link
  rw [Equiv.symm_apply_apply, equation571RawLinkEquivCanonicalInitialPair_value,
    initialLinkSupportPosition_pairDistance]
  unfold initialLinkSingleFactor initialLinkDistance
  rw [equation571CanonicalInitialLinkPair_map_line M lowest link]
  rfl

/-- The relaxed product on NEW pair identities, using their actual bottom
endpoints and the original normalized physical labels. -/
def initialLinkReplacementFactor (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} (epsilon : ℝ)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) : ℝ :=
  ∏ edge : InitialLinkReplacementEdge M candidate,
    initialLinkRelaxedFactor (boundary edge.1) d epsilon
      (particleLinePairDistance labels.toLineLabeling z
        (Sym2.map (fun bottom : M.data.incidence.BottomEnd =>
          M.data.incidence.lineOfEdge bottom.1)
          (initialLinkReplacementBottomEndpoints M lowest candidate edge)))

/-- Exact new endpoint transport, hence equality of the actual relaxed
product with the supported-pair product used in the geometric proof. -/
theorem initialLinkReplacementFactor_eq_support_product
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} (epsilon : ℝ)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    initialLinkReplacementFactor M lowest labels boundary epsilon z candidate =
      ∏ pair ∈ candidate.pairs, initialLinkRelaxedFactor (boundary pair) d epsilon
        (initialLinkPairDistance (initialLinkSupportPosition M lowest labels z) pair) := by
  classical
  unfold initialLinkReplacementFactor
  calc
    _ = ∏ edge : InitialLinkReplacementEdge M candidate,
        initialLinkRelaxedFactor (boundary edge.1) d epsilon
          (initialLinkPairDistance (initialLinkSupportPosition M lowest labels z) edge.1) := by
      apply Fintype.prod_congr
      intro edge
      rw [initialLinkSupportPosition_pairDistance]
      congr 2
      unfold initialLinkReplacementBottomEndpoints initialLinkReplacementBottomEmbedding
      rw [Sym2.map_map]
      congr 1
      funext vertex
      exact M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _
    _ = _ := (Finset.prod_subtype candidate.pairs (fun _ => Iff.rfl)
      (fun pair => initialLinkRelaxedFactor (boundary pair) d epsilon
        (initialLinkPairDistance (initialLinkSupportPosition M lowest labels z) pair))).symm

end

end Boltzmann.Molecule.Section10
