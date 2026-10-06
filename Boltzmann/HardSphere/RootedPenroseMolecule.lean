module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseOutputComponents
public import Boltzmann.HardSphere.ClusterExpansion
public import Boltzmann.HardSphere.PenroseMolecules
public import Boltzmann.Molecule.DeletedClusters
public import Boltzmann.Molecule.EdgeOrder
public import Mathlib.Data.Prod.Lex

/-!
# The possible-overlap graph of a fixed C-molecule

This file supplies the molecule-level static graph used in proof part 4 of
Proposition 5.10.  Its vertices are the exact connected components of a fixed
one-layer C-molecule, including atom-free particle lines as isolated
components.  Its edge identities are the possible cross-line edge pairs
whose endpoints belong to different components.  They are not O-atoms that
already occur in the base molecule.

The construction is deliberately separated from iterated O-creation.  For a
chosen subset `G`, the generic graph `graphAt G` is already the paper's
abstract cluster graph `Cl_G`.  Identifying it with the auxiliary cluster
graph of a concretely constructed molecule `M_G` requires the later
simultaneous-creation bridge.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## The canonical physical labeling of a full-particle-set C-molecule -/

/-- The literal one-based natural-number labeling carried by a
Definition-5.3 C-molecule whose particle set is `[N]`. -/
def definition510BaseLineLabeling {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    LineLabeling base.1.data.incidence ℕ where
  toEmbedding :=
    { toFun := fun line ↦ (base.1.lineLabelEquiv line).1.1
      inj' := by
        intro first second heq
        apply base.1.lineLabelEquiv.injective
        apply Subtype.ext
        apply Subtype.ext
        exact heq }

@[simp]
theorem definition510BaseLineLabeling_apply {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (line : base.1.data.incidence.Line) :
    definition510BaseLineLabeling base line = base.1.particleLabel line :=
  rfl

/-- The canonical base labeling has exactly the printed full image `[N]`. -/
theorem definition510BaseLineLabeling_labelSet {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    (definition510BaseLineLabeling base).labelSet = Finset.Icc 1 N := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hline⟩ :=
      ((definition510BaseLineLabeling base).mem_labelSet label).1 hlabel
    rw [← hline]
    exact (base.1.lineLabelEquiv line).1.2
  · intro hlabel
    let particle : Definition46ParticleLabel N := ⟨label, hlabel⟩
    have hparticle : particle ∈ base.1.particleSet := by
      rw [base.2]
      exact Finset.mem_univ particle
    let subsetLabel : Definition51SubsetLabel base.1.particleSet :=
      ⟨particle, hparticle⟩
    let line : base.1.data.incidence.Line :=
      base.1.lineLabelEquiv.symm subsetLabel
    apply ((definition510BaseLineLabeling base).mem_labelSet label).2
    refine ⟨line, ?_⟩
    change (base.1.lineLabelEquiv line).1.1 = label
    rw [show base.1.lineLabelEquiv line = subsetLabel by
      exact base.1.lineLabelEquiv.apply_symm_apply subsetLabel]

/-- The fixed base C-molecule regarded as a labeled molecule with its
physical one-based particle labels. -/
def definition510BaseLabeledMolecule {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) : LabeledMolecule where
  data := base.1.data
  wellFormed := base.1.wellFormed
  labels := definition510BaseLineLabeling base

@[simp]
theorem definition510BaseLabeledMolecule_data {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    (definition510BaseLabeledMolecule base).data = base.1.data :=
  rfl

@[simp]
theorem definition510BaseLabeledMolecule_labels {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (line : base.1.data.incidence.Line) :
    (definition510BaseLabeledMolecule base).labels line =
      base.1.particleLabel line :=
  rfl

/-! ## Exact vertices and possible O-atoms -/

/-- The cluster carrier for Part 4: complete components of the base
C-molecule.  The edge-incidence quotient retains each atom-free particle
line as an isolated component. -/
abbrev Definition510BaseCluster {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :=
  base.1.data.incidence.MoleculeComponent

/-- For the C-molecule used in Part 1, the exact clusters obtained after
deleting all O-atoms are canonically the complete molecule components. -/
def definition510BaseDeletedClusterEquiv {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    base.1.data.incidence.DeletedCluster ≃ Definition510BaseCluster base :=
  base.1.isCMolecule.deletedClusterEquivMoleculeComponent

@[simp]
theorem definition510BaseDeletedClusterEquiv_apply_edge {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (edge : base.1.data.incidence.Edge) :
    definition510BaseDeletedClusterEquiv base
        (base.1.data.incidence.deletedClusterOfEdge edge) =
      base.1.data.incidence.moleculeComponentOfEdge edge :=
  rfl

noncomputable instance definition510BaseClusterFintype {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    Fintype (Definition510BaseCluster base) :=
  Fintype.ofFinite _

noncomputable instance definition510BaseClusterDecidableEq {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    DecidableEq (Definition510BaseCluster base) :=
  Classical.decEq _

/-- Edge ownership and particle-line ownership give the same exact base
component. -/
@[simp]
theorem definition510BaseClusterOfEdge_eq_clusterOfLine {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (edge : base.1.data.incidence.Edge) :
    base.1.data.incidence.moleculeComponentOfEdge edge =
      base.1.data.incidence.moleculeComponentOfLine
        base.1.wellFormed.lineEndWellFormed
        (base.1.data.incidence.lineOfEdge edge) :=
  base.1.data.incidence
    |>.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      base.1.wellFormed.linePathWellFormed
      (base.1.data.incidence.lineOfEdge edge) edge rfl

/-- Edges in different base C-components necessarily belong to different
particle lines. -/
theorem definition510DifferentComponents_lines_ne {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (first second : base.1.data.incidence.Edge)
    (hcomponents :
      base.1.data.incidence.moleculeComponentOfEdge first ≠
        base.1.data.incidence.moleculeComponentOfEdge second) :
    base.1.data.incidence.lineOfEdge first ≠
      base.1.data.incidence.lineOfEdge second := by
  intro hline
  apply hcomponents
  rw [definition510BaseClusterOfEdge_eq_clusterOfLine,
    definition510BaseClusterOfEdge_eq_clusterOfLine, hline]

/-- A possible O-atom `o = (e,e')` in the set `E` of Proposition 5.10.

The physical labels canonically orient the pair, and the final inequality is
the source condition that the two edges belong to different base
C-components. -/
abbrev Definition510PossibleOverlap {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :=
  {pair : Definition57CanonicalJoinableEdgePair
      (definition510BaseLabeledMolecule base) //
    base.1.data.incidence.moleculeComponentOfEdge pair.1.1 ≠
      base.1.data.incidence.moleculeComponentOfEdge pair.1.2}

noncomputable instance definition510PossibleOverlapFintype {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    Fintype (Definition510PossibleOverlap base) :=
  Fintype.ofFinite _

noncomputable instance definition510PossibleOverlapDecidableEq {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    DecidableEq (Definition510PossibleOverlap base) :=
  Classical.decEq _

namespace Definition510PossibleOverlap

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}

/-- The first source edge of a possible overlap. -/
def firstEdge (overlap : Definition510PossibleOverlap base) :
    base.1.data.incidence.Edge :=
  overlap.1.1.1

/-- The second source edge of a possible overlap. -/
def secondEdge (overlap : Definition510PossibleOverlap base) :
    base.1.data.incidence.Edge :=
  overlap.1.1.2

@[simp]
theorem firstEdge_line_label_lt_secondEdge_line_label
    (overlap : Definition510PossibleOverlap base) :
    definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge overlap.firstEdge) <
      definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge overlap.secondEdge) :=
  overlap.1.2

@[simp]
theorem firstEdge_ne_secondEdge
    (overlap : Definition510PossibleOverlap base) :
    overlap.firstEdge ≠ overlap.secondEdge :=
  Definition57CanonicalJoinableEdgePair.edges_ne overlap.1

@[simp]
theorem firstLine_ne_secondLine
    (overlap : Definition510PossibleOverlap base) :
    base.1.data.incidence.lineOfEdge overlap.firstEdge ≠
      base.1.data.incidence.lineOfEdge overlap.secondEdge :=
  Definition57CanonicalJoinableEdgePair.lines_ne overlap.1

@[simp]
theorem endpoint_components_ne
    (overlap : Definition510PossibleOverlap base) :
    base.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge ≠
      base.1.data.incidence.moleculeComponentOfEdge overlap.secondEdge :=
  overlap.2

end Definition510PossibleOverlap

/-- If the first physical label is not smaller, distinct base components
force the reverse strict ordering. -/
theorem definition510SecondLabel_lt_firstLabel_of_not_lt {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (first second : base.1.data.incidence.Edge)
    (hcomponents :
      base.1.data.incidence.moleculeComponentOfEdge first ≠
        base.1.data.incidence.moleculeComponentOfEdge second)
    (hlt : ¬ definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge first) <
      definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge second)) :
    definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge second) <
      definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge first) := by
  have hlines :=
    definition510DifferentComponents_lines_ne base first second hcomponents
  have hlabels :
      definition510BaseLineLabeling base
          (base.1.data.incidence.lineOfEdge first) ≠
        definition510BaseLineLabeling base
          (base.1.data.incidence.lineOfEdge second) := by
    intro heq
    exact hlines ((definition510BaseLineLabeling base).injective heq)
  omega

/-- The unordered source-edge pair completely determines a possible-overlap
identity; the physical-label orientation introduces no duplicates. -/
theorem definition510PossibleOverlap_edgePair_injective {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    Function.Injective (fun overlap : Definition510PossibleOverlap base =>
      Sym2.mk overlap.firstEdge overlap.secondEdge) := by
  intro first second hpairs
  rcases Sym2.eq_iff.mp hpairs with hdirect | hswap
  · apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hdirect.1 hdirect.2
  · have hfirst := first.firstEdge_line_label_lt_secondEdge_line_label
    have hsecond := second.firstEdge_line_label_lt_secondEdge_line_label
    rw [hswap.1, hswap.2] at hfirst
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt hsecond)) hfirst)

/-- Every unordered pair of edges in different base C-components has one and
only one identity in the paper's possible-overlap carrier `E`. -/
theorem existsUnique_definition510PossibleOverlap_of_differentComponents
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (first second : base.1.data.incidence.Edge)
    (hcomponents :
      base.1.data.incidence.moleculeComponentOfEdge first ≠
        base.1.data.incidence.moleculeComponentOfEdge second) :
    ∃! overlap : Definition510PossibleOverlap base,
      Sym2.mk overlap.firstEdge overlap.secondEdge = Sym2.mk first second := by
  by_cases hlt : definition510BaseLineLabeling base
      (base.1.data.incidence.lineOfEdge first) <
    definition510BaseLineLabeling base
      (base.1.data.incidence.lineOfEdge second)
  · let overlap : Definition510PossibleOverlap base :=
      ⟨⟨(first, second), hlt⟩, hcomponents⟩
    have hoverlap :
        Sym2.mk overlap.firstEdge overlap.secondEdge =
          Sym2.mk first second :=
      rfl
    refine ⟨overlap, hoverlap, ?_⟩
    intro other hother
    apply definition510PossibleOverlap_edgePair_injective base
    exact hother.trans hoverlap.symm
  · have hreverse :=
      definition510SecondLabel_lt_firstLabel_of_not_lt base first second
        hcomponents hlt
    let overlap : Definition510PossibleOverlap base :=
      ⟨⟨(second, first), hreverse⟩, hcomponents.symm⟩
    have hoverlap :
        Sym2.mk overlap.firstEdge overlap.secondEdge =
          Sym2.mk first second :=
      Sym2.eq_swap
    refine ⟨overlap, hoverlap, ?_⟩
    intro other hother
    apply definition510PossibleOverlap_edgePair_injective base
    exact hother.trans hoverlap.symm

/-! ## The paper's physical order on possible overlaps -/

/-- The four-entry lexicographic key from proof part 4 of Proposition 5.10:
first particle label, second particle label, first edge position, and second
edge position. -/
abbrev Definition510PossibleOverlapOrderKey :=
  ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))

/-- The first coordinate of the physical overlap-order key. -/
def Definition510PossibleOverlapOrderKey.firstLabel
    (key : Definition510PossibleOverlapOrderKey) : ℕ :=
  (ofLex key).1

/-- The second coordinate of the physical overlap-order key. -/
def Definition510PossibleOverlapOrderKey.secondLabel
    (key : Definition510PossibleOverlapOrderKey) : ℕ :=
  (ofLex (ofLex key).2).1

/-- The bottom-to-top position of the first edge in the physical
overlap-order key. -/
def Definition510PossibleOverlapOrderKey.firstPosition
    (key : Definition510PossibleOverlapOrderKey) : ℕ :=
  (ofLex (ofLex (ofLex key).2).2).1

/-- The bottom-to-top position of the second edge in the physical
overlap-order key. -/
def Definition510PossibleOverlapOrderKey.secondPosition
    (key : Definition510PossibleOverlapOrderKey) : ℕ :=
  (ofLex (ofLex (ofLex key).2).2).2

/-- The exact key used to compare possible O-atoms.  `edgePosition`
increases from the descendant end toward the ancestor end of a particle
line, so its ordinary natural-number order realizes `descendant < ancestor`.
-/
def definition510PossibleOverlapOrderKey {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base) :
    Definition510PossibleOverlapOrderKey :=
  toLex
    (definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge overlap.firstEdge),
      toLex
        (definition510BaseLineLabeling base
            (base.1.data.incidence.lineOfEdge overlap.secondEdge),
          toLex
            (base.1.wellFormed.linePathWellFormed.edgePosition
                overlap.firstEdge,
              base.1.wellFormed.linePathWellFormed.edgePosition
                overlap.secondEdge)))

@[simp]
theorem definition510PossibleOverlapOrderKey_firstLabel {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base) :
    (definition510PossibleOverlapOrderKey base overlap).firstLabel =
      definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge overlap.firstEdge) :=
  rfl

@[simp]
theorem definition510PossibleOverlapOrderKey_secondLabel {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base) :
    (definition510PossibleOverlapOrderKey base overlap).secondLabel =
      definition510BaseLineLabeling base
        (base.1.data.incidence.lineOfEdge overlap.secondEdge) :=
  rfl

@[simp]
theorem definition510PossibleOverlapOrderKey_firstPosition {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base) :
    (definition510PossibleOverlapOrderKey base overlap).firstPosition =
      base.1.wellFormed.linePathWellFormed.edgePosition overlap.firstEdge :=
  rfl

@[simp]
theorem definition510PossibleOverlapOrderKey_secondPosition {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base) :
    (definition510PossibleOverlapOrderKey base overlap).secondPosition =
      base.1.wellFormed.linePathWellFormed.edgePosition overlap.secondEdge :=
  rfl

/-- Distinct possible O-atoms have distinct physical ordering keys. -/
theorem definition510PossibleOverlapOrderKey_injective {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    Function.Injective (definition510PossibleOverlapOrderKey base) := by
  intro first second hkey
  have hfirstLabel := congrArg
    Definition510PossibleOverlapOrderKey.firstLabel hkey
  have hsecondLabel := congrArg
    Definition510PossibleOverlapOrderKey.secondLabel hkey
  have hfirstPosition := congrArg
    Definition510PossibleOverlapOrderKey.firstPosition hkey
  have hsecondPosition := congrArg
    Definition510PossibleOverlapOrderKey.secondPosition hkey
  simp only [definition510PossibleOverlapOrderKey_firstLabel] at hfirstLabel
  simp only [definition510PossibleOverlapOrderKey_secondLabel] at hsecondLabel
  simp only [definition510PossibleOverlapOrderKey_firstPosition]
    at hfirstPosition
  simp only [definition510PossibleOverlapOrderKey_secondPosition]
    at hsecondPosition
  have hfirstLine :
      base.1.data.incidence.lineOfEdge first.firstEdge =
        base.1.data.incidence.lineOfEdge second.firstEdge :=
    (definition510BaseLineLabeling base).injective hfirstLabel
  have hsecondLine :
      base.1.data.incidence.lineOfEdge first.secondEdge =
        base.1.data.incidence.lineOfEdge second.secondEdge :=
    (definition510BaseLineLabeling base).injective hsecondLabel
  have hfirstEdge : first.firstEdge = second.firstEdge :=
    base.1.wellFormed.linePathWellFormed
      |>.edgePosition_injective_of_same_line hfirstLine hfirstPosition
  have hsecondEdge : first.secondEdge = second.secondEdge :=
    base.1.wellFormed.linePathWellFormed
      |>.edgePosition_injective_of_same_line hsecondLine hsecondPosition
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hfirstEdge hsecondEdge

/-- The linear order used by the rooted Penrose algorithm is definitionally
the paper's four-coordinate lexicographic order. -/
noncomputable instance definition510PossibleOverlapLinearOrder {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    LinearOrder (Definition510PossibleOverlap base) :=
  LinearOrder.lift' (definition510PossibleOverlapOrderKey base)
    (definition510PossibleOverlapOrderKey_injective base)

@[simp]
theorem definition510PossibleOverlap_lt_iff_key_lt {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (first second : Definition510PossibleOverlap base) :
    first < second ↔
      definition510PossibleOverlapOrderKey base first <
        definition510PossibleOverlapOrderKey base second :=
  Iff.rfl

/-- The unordered pair of exact base components joined by one possible
O-atom. -/
def definition510PossibleOverlapEndpoints {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base) :
    Sym2 (Definition510BaseCluster base) :=
  Sym2.mk
    (base.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
    (base.1.data.incidence.moleculeComponentOfEdge overlap.secondEdge)

/-- The static multigraph of all possible O-atoms for the fixed base
C-molecule.  Parallel possible overlaps remain distinct edge identities. -/
def definition510PossibleOverlapGraph {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    FiniteUndirectedMultigraph
      (Definition510BaseCluster base) (Definition510PossibleOverlap base) where
  endpoints := definition510PossibleOverlapEndpoints base

@[simp]
theorem definition510PossibleOverlapGraph_connects_iff {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base)
    (first second : Definition510BaseCluster base) :
    (definition510PossibleOverlapGraph base).Connects overlap first second ↔
      Sym2.mk
          (base.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
          (base.1.data.incidence.moleculeComponentOfEdge overlap.secondEdge) =
        Sym2.mk first second :=
  Iff.rfl

/-! ## Root components and the static rooted data -/

/-- The unique base particle line carrying a physical label in `[N]`. -/
def definition510BaseLineOfParticleLabel {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (label : Definition46ParticleLabel N) :
    base.1.data.incidence.Line :=
  base.1.lineLabelEquiv.symm ⟨label, by
    rw [base.2]
    exact Finset.mem_univ label⟩

@[simp]
theorem definition510BaseLineOfParticleLabel_particleLabel {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (label : Definition46ParticleLabel N) :
    base.1.particleLabel (definition510BaseLineOfParticleLabel base label) =
      label := by
  change
    (base.1.lineLabelEquiv
      (base.1.lineLabelEquiv.symm ⟨label, by
        rw [base.2]
        exact Finset.mem_univ label⟩)).1 = label
  rw [base.1.lineLabelEquiv.apply_symm_apply]

/-- The root carrier in proof part 4 is the externally fixed literal set
`[s]`, not the intrinsic root-line set of the full base C-molecule. -/
abbrev Definition510Root (s : ℕ) := Definition46ParticleLabel s

/-- The canonical inclusion of the externally fixed root label `[s]` into
the full base label carrier `[N]`. -/
def definition510RootAmbientLabel {N s : ℕ} (s_le_N : s ≤ N)
    (root : Definition510Root s) : Definition46ParticleLabel N :=
  ⟨root.1, by
    have hroot := Finset.mem_Icc.mp root.2
    exact Finset.mem_Icc.mpr ⟨hroot.1, hroot.2.trans s_le_N⟩⟩

/-- The literal inclusion `[s] -> [N]` used by proof part 4. -/
def definition510RootAmbientEmbedding {N s : ℕ} (s_le_N : s ≤ N) :
    Definition510Root s ↪ Definition46ParticleLabel N where
  toFun := definition510RootAmbientLabel s_le_N
  inj' := by
    intro first second heq
    apply Subtype.ext
    simpa [definition510RootAmbientLabel] using
      congrArg (fun label : Definition46ParticleLabel N => label.1) heq

@[simp]
theorem definition510RootAmbientEmbedding_apply {N s : ℕ}
    (s_le_N : s ≤ N) (root : Definition510Root s) :
    definition510RootAmbientEmbedding s_le_N root =
      definition510RootAmbientLabel s_le_N root :=
  rfl

@[simp]
theorem definition510RootAmbientLabel_val {N s : ℕ} (s_le_N : s ≤ N)
    (root : Definition510Root s) :
    (definition510RootAmbientLabel s_le_N root).1 = root.1 :=
  rfl

/-- The base particle line whose physical label is the selected root
`r ∈ [s]`. -/
def definition510RootLine {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (root : Definition510Root s) : base.1.data.incidence.Line :=
  definition510BaseLineOfParticleLabel base
    (definition510RootAmbientLabel s_le_N root)

@[simp]
theorem definition510RootLine_particleLabel {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (root : Definition510Root s) :
    (base.1.particleLabel (definition510RootLine base s_le_N root)).1 =
      root.1 :=
  by
    rw [definition510RootLine,
      definition510BaseLineOfParticleLabel_particleLabel]
    exact definition510RootAmbientLabel_val s_le_N root

/-- Distinct external root labels select distinct base particle lines. -/
theorem definition510RootLine_injective {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N) :
    Function.Injective (definition510RootLine base s_le_N) := by
  intro first second hline
  apply Subtype.ext
  simpa only [definition510RootLine_particleLabel] using
    congrArg (fun line => (base.1.particleLabel line).1) hline

/-- The exact complete component containing the externally selected root
particle. -/
def definition510RootCluster {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (root : Definition510Root s) : Definition510BaseCluster base :=
  base.1.data.incidence.moleculeComponentOfLine
    base.1.wellFormed.lineEndWellFormed
    (definition510RootLine base s_le_N root)

/-- The molecule-level rooted graph data underlying the Part-4 algorithm.
The edge order is installed separately because it is the paper's
lexicographic physical order, not an arbitrary finite order. -/
def definition510RootedTruncatedPenroseData {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N) :
    RootedTruncatedPenroseData
      (Definition510BaseCluster base)
      (Definition510PossibleOverlap base)
      (Definition510Root s) where
  clusterGraph := definition510PossibleOverlapGraph base
  rootCluster := definition510RootCluster base s_le_N

@[simp]
theorem definition510RootedTruncatedPenroseData_rootCluster {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (root : Definition510Root s) :
    (definition510RootedTruncatedPenroseData base s_le_N).rootCluster root =
      base.1.data.incidence.moleculeComponentOfLine
        base.1.wellFormed.lineEndWellFormed
        (definition510RootLine base s_le_N root) :=
  rfl

/-! ## Molecule-specialized selection and equations (5.20), (5.23) -/

/-- The complete finite set `E` of possible O-atoms for the fixed base
C-molecule. -/
def definition510PossibleOverlapSet {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    Finset (Definition510PossibleOverlap base) :=
  Finset.univ

/-- The Part-4 Penrose selection specialized to a fixed base C-molecule and
the externally selected roots `[s]`. -/
abbrev definition510PenroseSelection {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (G : Finset (Definition510PossibleOverlap base)) :
    Finset (Definition510PossibleOverlap base) :=
  (definition510RootedTruncatedPenroseData base s_le_N).selection Lambda G

/-- Every selected possible overlap was present in the input subset. -/
theorem definition510PenroseSelection_subset {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (G : Finset (Definition510PossibleOverlap base)) :
    definition510PenroseSelection base s_le_N Lambda G ⊆ G := by
  classical
  simpa [definition510PenroseSelection] using
    (definition510RootedTruncatedPenroseData base s_le_N)
      |>.selection_subset Lambda G

/-- The selected possible O-atoms form a forest on the exact base-component
carrier. -/
theorem definition510PenroseSelection_isForest {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (G : Finset (Definition510PossibleOverlap base)) :
    ((definition510RootedTruncatedPenroseData base s_le_N).graphAt
      (definition510PenroseSelection base s_le_N Lambda G)).IsForest := by
  classical
  simpa [definition510PenroseSelection] using
    (definition510RootedTruncatedPenroseData base s_le_N)
      |>.selection_isForest Lambda G

/-- The literal range forests for the molecule-specialized selection. -/
abbrev Definition510SelectionForest {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) :=
  (definition510RootedTruncatedPenroseData base s_le_N)
    |>.SelectionForest Lambda (definition510PossibleOverlapSet base)

/-- The base clusters belonging to the discarded C-molecule `M'`: exactly
the `Cl_F` components containing no external root cluster from `[s]`. -/
abbrev Definition510DiscardedCluster {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (F : Definition510SelectionForest base s_le_N Lambda) :=
  {cluster : Definition510BaseCluster base //
    cluster ∈
      ((definition510RootedTruncatedPenroseData base s_le_N)
        |>.discardedClusters F.1)}

/-- The possible O-atoms with both endpoint clusters in the discarded
C-molecule `M'`. -/
def definition510DiscardedInternalOverlapSet {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (F : Definition510SelectionForest base s_le_N Lambda) :
    Finset (Definition510PossibleOverlap base) :=
  (definition510RootedTruncatedPenroseData base s_le_N)
    |>.discardedInternalEdges (definition510PossibleOverlapSet base) F.1

/-- The numerical certificate for the molecule-specialized rooted
construction. -/
theorem definition510RootedTruncatedPenroseCertificate {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda) :
    RootedTruncatedPenroseData.RootedTruncatedPenroseCertificate
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda where
  two_le_Lambda := two_le_Lambda

/-- The exact Case-1/Case-2 forbidden regime attached to a molecule-level
selection output. -/
abbrev definition510SelectionForestRegime {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda) :=
  (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda
    two_le_Lambda).regime F

/-- The literal `AL(F)` on the molecule's complete possible-overlap set. -/
def definition510PenroseAllowedSet {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Finset (Definition510PossibleOverlap base) :=
  penroseAllowedSet (definition510PossibleOverlapSet base) F.1
    ((definition510RootedTruncatedPenroseData base s_le_N).forbiddenSet
      (definition510PossibleOverlapSet base)
      (definition510SelectionForestRegime base s_le_N Lambda
        two_le_Lambda F))

/-- The literal `AL'(F)` obtained by removing possible overlaps internal to
the discarded C-molecule `M'` from `AL(F)`. -/
def definition510PenroseAllowedPrime {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Finset (Definition510PossibleOverlap base) :=
  penroseAllowedPrime (definition510PossibleOverlapSet base) F.1
    ((definition510RootedTruncatedPenroseData base s_le_N).forbiddenSet
      (definition510PossibleOverlapSet base)
      (definition510SelectionForestRegime base s_le_N Lambda
        two_le_Lambda F))
    (definition510DiscardedInternalOverlapSet base s_le_N Lambda F)

/-- If every rooted component of a selected output is small, its constructed
forbidden regime is exactly Case 1. -/
theorem definition510SelectionForestRegime_eq_case1 {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (hall : (definition510RootedTruncatedPenroseData base s_le_N)
      |>.AllRootComponentsSmall Lambda F.1) :
    definition510SelectionForestRegime base s_le_N Lambda two_le_Lambda F =
      .case1 hall := by
  generalize hregime :
    definition510SelectionForestRegime base s_le_N Lambda
      two_le_Lambda F = regime
  cases regime with
  | case1 other => congr
  | case2 boundary =>
      have hsmall := hall boundary.r0
      rw [boundary.component_card_eq] at hsmall
      omega

/-- The regular output classification from proof part 1: in Case 1 every
connected component of the selected exact overlap graph contains fewer than
`Lambda` base clusters. -/
theorem definition510Case1ComponentClusterCount_lt {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (hall : (definition510RootedTruncatedPenroseData base s_le_N)
      |>.AllRootComponentsSmall Lambda F.1)
    (component : ((definition510RootedTruncatedPenroseData base s_le_N)
      |>.graphAt F.1).Component) :
    (((definition510RootedTruncatedPenroseData base s_le_N)
      |>.graphAt F.1).componentVertices component).card < Lambda :=
  (definition510RootedTruncatedPenroseData base s_le_N)
    |>.output_component_card_lt_case1
      (definition510PossibleOverlapSet base) two_le_Lambda F hall component

/-- The error output upper bound from proof part 1: in Case 2 every
connected component has at most `Lambda` base clusters. -/
theorem definition510Case2ComponentClusterCount_le {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    (component : ((definition510RootedTruncatedPenroseData base s_le_N)
      |>.graphAt F.1).Component) :
    (((definition510RootedTruncatedPenroseData base s_le_N)
      |>.graphAt F.1).componentVertices component).card ≤ Lambda :=
  (definition510RootedTruncatedPenroseData base s_le_N)
    |>.output_component_card_le_case2 Lambda
      (definition510PossibleOverlapSet base) F boundary component

/-- The error output saturation statement from proof part 1: in Case 2
there is exactly one connected component containing `Lambda` base clusters. -/
theorem definition510Case2ExistsUniqueSaturatedComponent {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1) :
    ∃! component : ((definition510RootedTruncatedPenroseData base s_le_N)
        |>.graphAt F.1).Component,
      (((definition510RootedTruncatedPenroseData base s_le_N)
        |>.graphAt F.1).componentVertices component).card = Lambda :=
  (definition510RootedTruncatedPenroseData base s_le_N)
    |>.existsUnique_output_component_card_eq_case2 Lambda
      (definition510PossibleOverlapSet base) F boundary

/-- Every literal selection output satisfies exactly the size alternative
used to define the paper's regular and error families.  The two branches are
constructed by the rooted algorithm; no component-size certificate is an
input to this theorem. -/
theorem definition510SelectionForestComponentClassification {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    (∀ component : ((definition510RootedTruncatedPenroseData base s_le_N)
        |>.graphAt F.1).Component,
      (((definition510RootedTruncatedPenroseData base s_le_N)
        |>.graphAt F.1).componentVertices component).card < Lambda) ∨
      ((∀ component :
          ((definition510RootedTruncatedPenroseData base s_le_N)
            |>.graphAt F.1).Component,
        (((definition510RootedTruncatedPenroseData base s_le_N)
          |>.graphAt F.1).componentVertices component).card ≤ Lambda) ∧
        ∃! component :
          ((definition510RootedTruncatedPenroseData base s_le_N)
            |>.graphAt F.1).Component,
          (((definition510RootedTruncatedPenroseData base s_le_N)
            |>.graphAt F.1).componentVertices component).card = Lambda) := by
  generalize hregime :
    definition510SelectionForestRegime base s_le_N Lambda
      two_le_Lambda F = regime
  cases regime with
  | case1 hall =>
      left
      exact fun component => definition510Case1ComponentClusterCount_lt
        base s_le_N Lambda two_le_Lambda F hall component
  | case2 boundary =>
      right
      exact ⟨fun component => definition510Case2ComponentClusterCount_le
        base s_le_N Lambda F boundary component,
        definition510Case2ExistsUniqueSaturatedComponent
          base s_le_N Lambda F boundary⟩

/-- Equation (5.20) for the actual possible-overlap graph of one fixed base
C-molecule.  The forbidden regime and all six clauses are constructed, not
supplied as hypotheses. -/
theorem definition510Equation520 {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (G : Finset (Definition510PossibleOverlap base))
    (F : Definition510SelectionForest base s_le_N Lambda) :
    definition510PenroseSelection base s_le_N Lambda G = F.1 ↔
      F.1 ⊆ G ∧
        Disjoint
          ((definition510RootedTruncatedPenroseData base s_le_N).forbiddenSet
            (definition510PossibleOverlapSet base)
            ((definition510RootedTruncatedPenroseData base s_le_N)
              |>.selectionForestRegime Lambda
                (definition510PossibleOverlapSet base) two_le_Lambda F)) G := by
  classical
  have hG : G ∈ (definition510PossibleOverlapSet base).powerset :=
    Finset.mem_powerset.mpr (by
      simp [definition510PossibleOverlapSet])
  exact (definition510RootedTruncatedPenroseData base s_le_N)
    |>.equation520_selectionForestRegime Lambda
      (definition510PossibleOverlapSet base) two_le_Lambda G hG F

/-- Equation (5.21) on the actual molecule possible-overlap carrier:
`AL(F)` is the disjoint union of possible overlaps internal to the discarded
C-molecule `M'` and the residual set `AL'(F)`. -/
theorem definition510Equation521 {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    definition510PenroseAllowedSet base s_le_N Lambda two_le_Lambda F =
      definition510DiscardedInternalOverlapSet base s_le_N Lambda F ∪
        definition510PenroseAllowedPrime base s_le_N Lambda
          two_le_Lambda F := by
  classical
  unfold definition510PenroseAllowedSet
    definition510PenroseAllowedPrime
    definition510DiscardedInternalOverlapSet
  exact (definition510RootedTruncatedPenroseData base s_le_N)
    |>.equation521_rootedTruncatedAllowedSet Lambda
      (definition510PossibleOverlapSet base) F
      (definition510SelectionForestRegime base s_le_N Lambda
        two_le_Lambda F)

/-- Equation (5.22) on the actual molecule carrier.  In the regular family,
every possible overlap in `AL'(F)` joins two base clusters in one retained,
root-containing component of `Cl_F`. -/
theorem definition510Equation522 {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (hall : (definition510RootedTruncatedPenroseData base s_le_N)
      |>.AllRootComponentsSmall Lambda F.1)
    {edge : Definition510PossibleOverlap base}
    (hedge : edge ∈ definition510PenroseAllowedPrime base s_le_N
      Lambda two_le_Lambda F) :
    (definition510RootedTruncatedPenroseData base s_le_N)
      |>.EdgeInternalToRootedComponent F.1 edge := by
  classical
  unfold definition510PenroseAllowedPrime at hedge
  rw [definition510SelectionForestRegime_eq_case1
    base s_le_N Lambda two_le_Lambda F hall] at hedge
  exact (definition510RootedTruncatedPenroseData base s_le_N)
    |>.equation522_penroseAllowedPrime_internal F hall hedge

/-- Equation (5.27), obtained from the exact disjoint set decomposition in
(5.21), for an arbitrary commutative-ring-valued interaction event. -/
theorem definition510Equation527
    {R : Type*} [CommRing R] {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (event : Definition510PossibleOverlap base → R) :
    (∏ edge ∈ definition510PenroseAllowedSet base s_le_N Lambda
        two_le_Lambda F, (1 - event edge)) =
      (∏ edge ∈ definition510PenroseAllowedPrime base s_le_N Lambda
          two_le_Lambda F, (1 - event edge)) *
        ∏ edge ∈ definition510DiscardedInternalOverlapSet
          base s_le_N Lambda F, (1 - event edge) := by
  classical
  unfold definition510PenroseAllowedSet
    definition510PenroseAllowedPrime
    definition510DiscardedInternalOverlapSet
  exact equation527_allowedProduct_decomposition
    (definition510PossibleOverlapSet base) F.1
    ((definition510RootedTruncatedPenroseData base s_le_N).forbiddenSet
      (definition510PossibleOverlapSet base)
      (definition510SelectionForestRegime base s_le_N Lambda
        two_le_Lambda F))
    ((definition510RootedTruncatedPenroseData base s_le_N)
      |>.discardedInternalEdges
        (definition510PossibleOverlapSet base) F.1)
    ((definition510RootedTruncatedPenroseData base s_le_N)
      |>.discardedInternalEdges_subset_allowedSet Lambda
        (definition510PossibleOverlapSet base) F
        (definition510SelectionForestRegime base s_le_N Lambda
          two_le_Lambda F)) event

/-- Equation (5.23) on the molecule's exact possible-overlap carrier. -/
theorem definition510Equation523
    {R : Type*} [CommRing R] {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (event : Definition510PossibleOverlap base → R) :
    (∏ edge ∈ definition510PossibleOverlapSet base,
        (1 - event edge)) =
      ∑ F ∈ ((definition510RootedTruncatedPenroseCertificate base s_le_N
          Lambda two_le_Lambda).toPenroseMapSpecification.range
            (definition510PossibleOverlapSet base)),
        (((-1 : R) ^ F.1.card * ∏ edge ∈ F.1, event edge) *
          ∏ edge ∈ penroseAllowedSet
            (definition510PossibleOverlapSet base) F.1
            ((definition510RootedTruncatedPenroseData base s_le_N).forbiddenSet
              (definition510PossibleOverlapSet base)
              ((definition510RootedTruncatedPenroseCertificate base s_le_N
                Lambda two_le_Lambda).regime F)),
            (1 - event edge)) := by
  classical
  exact (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda
    two_le_Lambda).equation523_rootedTruncatedPenroseExpansion event

/-- Equation (5.24) on the exact molecule possible-overlap carrier.  This is
the expanded, source-facing form of (5.23): the selected possible overlaps
carry the event indicators and every edge of the constructed `AL(F)` carries
the complementary indicator. -/
theorem definition510Equation524
    {R : Type*} [CommRing R] {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (event : Definition510PossibleOverlap base → R) :
    (∏ edge ∈ definition510PossibleOverlapSet base,
        (1 - event edge)) =
      ∑ F ∈ ((definition510RootedTruncatedPenroseCertificate base s_le_N
          Lambda two_le_Lambda).toPenroseMapSpecification.range
            (definition510PossibleOverlapSet base)),
        (((-1 : R) ^ F.1.card * ∏ edge ∈ F.1, event edge) *
          ∏ edge ∈ definition510PenroseAllowedSet base s_le_N Lambda
            two_le_Lambda F, (1 - event edge)) := by
  simpa [definition510PenroseAllowedSet,
    definition510SelectionForestRegime] using
      definition510Equation523 base s_le_N Lambda two_le_Lambda event

/-- Equations (5.24) and (5.27) combined on the exact finite carrier.  Each
allowed-edge factor is split into `AL'(F)` and the possible overlaps internal
to the discarded cluster carrier.  No molecule or transport identification
from (5.25)--(5.29) is used here. -/
theorem definition510Equation524_splitAllowed
    {R : Type*} [CommRing R] {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (event : Definition510PossibleOverlap base → R) :
    (∏ edge ∈ definition510PossibleOverlapSet base,
        (1 - event edge)) =
      ∑ F ∈ ((definition510RootedTruncatedPenroseCertificate base s_le_N
          Lambda two_le_Lambda).toPenroseMapSpecification.range
            (definition510PossibleOverlapSet base)),
        (((-1 : R) ^ F.1.card * ∏ edge ∈ F.1, event edge) *
          ((∏ edge ∈ definition510PenroseAllowedPrime base s_le_N Lambda
              two_le_Lambda F, (1 - event edge)) *
            ∏ edge ∈ definition510DiscardedInternalOverlapSet
              base s_le_N Lambda F, (1 - event edge))) := by
  rw [definition510Equation524 base s_le_N Lambda two_le_Lambda event]
  apply Finset.sum_congr rfl
  intro F hF
  rw [definition510Equation527 base s_le_N Lambda two_le_Lambda F event]

end

end Boltzmann.HardSphere
