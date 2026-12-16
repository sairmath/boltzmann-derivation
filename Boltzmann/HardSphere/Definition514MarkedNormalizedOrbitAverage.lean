module

public import Boltzmann.HardSphere.Definition514MarkedPenroseSummandNaturality
public import Boltzmann.Molecule.Remark513OrbitTransport
public import Boltzmann.Molecule.Remark513Normalization

/-!
# The arbitrary-root marked orbit average in Proposition 5.16

Remark 5.13 does not evaluate a raw Penrose term on a Definition-3.3 class:
the term is generally not constant on that class.  It first chooses a fixed
finite particle-label set and averages over all assignments of its non-root
labels.  In equation (5.64) this convention is applied while the subset `H`
and its joint cumulant are present as genuine dependent data.

This file gives the corresponding construction for an arbitrary literal root
set `Q`.  The canonical non-root labels form a consecutive interval strictly
above every member of `Q`; thus the construction never identifies `Q` with an
initial segment.  A marked orbit term transports the *marked lines* and hence
the literal label set `H`, rather than pretending that `H` is invariant under
a non-root label permutation.

The cumulant input is packaged as an explicit sufficient
relabeling-coherent family.  Naturality under every equivalence of finite
marked carriers combines carrierwise symmetry with the cross-carrier
consistency described in Remark 5.17 as dependence only on `|H|`.
Proposition 5.16 itself states carrierwise symmetry and `E_∅ = 1`; this file
neither derives the stronger coherence from symmetry alone nor encodes the
empty-carrier normalization.  This coherence makes the dependent orbit
reindexing meaningful.  No raw-weight invariance under the coarse C599
relation is assumed or claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## An arbitrary-root normalized particle-label set -/

/-- The canonical labels reserved for the `n` non-root lines when the root
label set is the literal finite set `Q`.  Every label in this interval is
strictly larger than every label in `Q`. -/
def definition514CanonicalNonrootLabelSet (Q : Finset ℕ) (n : ℕ) :
    Finset ℕ :=
  Finset.Icc (Q.sup id + 1) (Q.sup id + n)

/-- The canonical non-root interval has exactly the requested cardinality. -/
@[simp] theorem definition514CanonicalNonrootLabelSet_card
    (Q : Finset ℕ) (n : ℕ) :
    (definition514CanonicalNonrootLabelSet Q n).card = n := by
  simp only [definition514CanonicalNonrootLabelSet, Nat.card_Icc]
  omega

/-- The arbitrary-`Q` analogue of the normalized label-set condition in
Remark 5.13. -/
def Definition514QNormalizedLabelSet
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) : Prop :=
  marked.molecule.1.labels.labelSet =
    Q ∪ definition514CanonicalNonrootLabelSet Q
      marked.molecule.1.data.layers.nonrootLineNumber

/-- For an arbitrary literal root set, the non-root count is the paper
particle count minus `|Q|`. -/
theorem definition514ExactFAtRoot_nonrootLineNumber_eq_particle_sub_rootCard
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) :
    M.1.data.layers.nonrootLineNumber =
      M.1.data.incidence.particleLineNumber - Q.card := by
  have hrootCount : M.1.data.layers.rootLineNumber = Q.card := by
    calc
      M.1.data.layers.rootLineNumber =
          (M.1.labels.rootLabelSet M.1.data.layers).card := by
        rw [LineLabeling.card_rootLabelSet]
      _ = Q.card := congrArg Finset.card
        (definition57ExactFAtRoot_rootLabelSet_eq M)
  have hpartition := M.1.data.layers.rootLineNumber_add_nonrootLineNumber
  rw [hrootCount] at hpartition
  omega

/-- The supremum of the one-based root interval is its endpoint, including
the empty interval at `s = 0`. -/
@[simp] theorem finsetSupId_Icc_one (s : ℕ) :
    (Finset.Icc 1 s).sup id = s := by
  apply le_antisymm
  · apply Finset.sup_le
    intro label hlabel
    exact (Finset.mem_Icc.mp hlabel).2
  · cases s with
    | zero => simp
    | succ s =>
        apply Finset.le_sup (f := id)
        simp

/-- At the paper root set `[s]`, arbitrary-`Q` normalization is exactly the
literal Remark-5.13 normalization `p(M) = [|M|_p]`. -/
theorem definition514QNormalizedLabelSet_iff_remark513_of_Icc
    {parameters : Definition57Parameters} {ell s : ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell
      (Finset.Icc 1 s)) :
    Definition514QNormalizedLabelSet marked ↔
      Remark513NormalizedLabelSet marked.molecule.1 := by
  have hroot := definition57ExactFAtRoot_rootLabelSet_eq marked.molecule
  have hrootCount := rootLineNumber_eq_of_rootLabelSet_eq_Icc
    marked.molecule.1 s hroot
  have hpartition :=
    marked.molecule.1.data.layers.rootLineNumber_add_nonrootLineNumber
  have hparticle : marked.molecule.1.data.incidence.particleLineNumber =
      s + marked.molecule.1.data.layers.nonrootLineNumber := by
    rw [hrootCount] at hpartition
    omega
  have hsets :
      Finset.Icc 1 s ∪ definition514CanonicalNonrootLabelSet
          (Finset.Icc 1 s)
          marked.molecule.1.data.layers.nonrootLineNumber =
        Finset.Icc 1 marked.molecule.1.data.incidence.particleLineNumber := by
    ext label
    simp only [definition514CanonicalNonrootLabelSet,
      finsetSupId_Icc_one, Finset.mem_union, Finset.mem_Icc]
    omega
  unfold Definition514QNormalizedLabelSet Remark513NormalizedLabelSet
  rw [hsets]

/-- The ordered target carrier for the canonical non-root labels. -/
abbrev Definition514CanonicalNonrootLabel
    (Q : Finset ℕ) (n : ℕ) :=
  {label : ℕ // label ∈ definition514CanonicalNonrootLabelSet Q n}

/-- Match the current non-root labels increasingly with the canonical
arbitrary-`Q` target interval. -/
def definition514NonrootLabelNormalizationOrderIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    {label : ℕ // label ∈
        marked.molecule.1.labels.nonrootLabelSet
          marked.molecule.1.data.layers} ≃o
      Definition514CanonicalNonrootLabel Q
        marked.molecule.1.data.layers.nonrootLineNumber := by
  let current := marked.molecule.1.labels.nonrootLabelSet
    marked.molecule.1.data.layers
  let target := definition514CanonicalNonrootLabelSet Q
    marked.molecule.1.data.layers.nonrootLineNumber
  have hcurrent : current.card =
      marked.molecule.1.data.layers.nonrootLineNumber := by
    dsimp only [current]
    exact marked.molecule.1.labels.card_nonrootLabelSet
      marked.molecule.1.data.layers
  have htarget : target.card =
      marked.molecule.1.data.layers.nonrootLineNumber := by
    exact definition514CanonicalNonrootLabelSet_card _ _
  exact (current.orderIsoOfFin hcurrent).symm.trans
    (target.orderIsoOfFin htarget)

/-- Match non-root lines, ordered by their old physical labels, with the
canonical arbitrary-`Q` interval. -/
def definition514NonrootLineNormalizationEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    NonrootLine marked.molecule.1.data.layers ≃
      Definition514CanonicalNonrootLabel Q
        marked.molecule.1.data.layers.nonrootLineNumber :=
  (nonrootLineEquivNonrootLabelSet marked.molecule.1).trans
    (definition514NonrootLabelNormalizationOrderIso marked).toEquiv

/-- The arbitrary-`Q` non-root normalization preserves the strict order of
the old non-root labels. -/
theorem definition514NonrootLineNormalizationEquiv_lt_iff
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (first second : NonrootLine marked.molecule.1.data.layers) :
    (definition514NonrootLineNormalizationEquiv marked first).1 <
        (definition514NonrootLineNormalizationEquiv marked second).1 ↔
      marked.molecule.1.labels first.1 <
        marked.molecule.1.labels second.1 := by
  change
    definition514NonrootLabelNormalizationOrderIso marked
        (nonrootLineEquivNonrootLabelSet marked.molecule.1 first) <
      definition514NonrootLabelNormalizationOrderIso marked
        (nonrootLineEquivNonrootLabelSet marked.molecule.1 second) ↔ _
  exact (definition514NonrootLabelNormalizationOrderIso marked).lt_iff_lt

/-- Keep every literal root label and send non-root lines increasingly to the
canonical interval above `Q.sup id`. -/
def definition514QNormalizedLabeling
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    LineLabeling marked.molecule.1.data.incidence ℕ where
  toEmbedding := {
    toFun := fun line ↦
      if hline : marked.molecule.1.data.layers.IsRootLine line then
        marked.molecule.1.labels line
      else
        (definition514NonrootLineNormalizationEquiv marked
          ⟨line, hline⟩).1
    inj' := by
      intro first second heq
      by_cases hfirst : marked.molecule.1.data.layers.IsRootLine first
      · by_cases hsecond : marked.molecule.1.data.layers.IsRootLine second
        · simp only [dite_eq_left hfirst, dite_eq_left hsecond] at heq
          exact marked.molecule.1.labels.injective heq
        · have hrootSet :=
            definition57ExactFAtRoot_rootLabelSet_eq marked.molecule
          have hfirstInRoot : marked.molecule.1.labels first ∈
              marked.molecule.1.labels.rootLabelSet
                marked.molecule.1.data.layers :=
            (marked.molecule.1.labels.mem_rootLabelSet
              marked.molecule.1.data.layers _).mpr ⟨first, hfirst, rfl⟩
          have hfirstMem : marked.molecule.1.labels first ∈ Q := by
            simpa only [hrootSet] using hfirstInRoot
          have hfirstUpper : marked.molecule.1.labels first ≤ Q.sup id :=
            Finset.le_sup (f := id) hfirstMem
          have hsecondMem :=
            (definition514NonrootLineNormalizationEquiv marked
              ⟨second, hsecond⟩).2
          have hsecondLower : Q.sup id + 1 ≤
              (definition514NonrootLineNormalizationEquiv marked
                ⟨second, hsecond⟩).1 :=
            (Finset.mem_Icc.mp hsecondMem).1
          simp only [dite_eq_left hfirst, dite_eq_right hsecond] at heq
          omega
      · by_cases hsecond : marked.molecule.1.data.layers.IsRootLine second
        · have hrootSet :=
              definition57ExactFAtRoot_rootLabelSet_eq marked.molecule
          have hsecondInRoot : marked.molecule.1.labels second ∈
              marked.molecule.1.labels.rootLabelSet
                marked.molecule.1.data.layers :=
            (marked.molecule.1.labels.mem_rootLabelSet
              marked.molecule.1.data.layers _).mpr ⟨second, hsecond, rfl⟩
          have hsecondMem : marked.molecule.1.labels second ∈ Q := by
            simpa only [hrootSet] using hsecondInRoot
          have hsecondUpper : marked.molecule.1.labels second ≤ Q.sup id :=
            Finset.le_sup (f := id) hsecondMem
          have hfirstMem :=
            (definition514NonrootLineNormalizationEquiv marked
              ⟨first, hfirst⟩).2
          have hfirstLower : Q.sup id + 1 ≤
              (definition514NonrootLineNormalizationEquiv marked
                ⟨first, hfirst⟩).1 :=
            (Finset.mem_Icc.mp hfirstMem).1
          simp only [dite_eq_right hfirst, dite_eq_left hsecond] at heq
          omega
        · simp only [dite_eq_right hfirst, dite_eq_right hsecond] at heq
          have htarget :
              definition514NonrootLineNormalizationEquiv marked
                  ⟨first, hfirst⟩ =
                definition514NonrootLineNormalizationEquiv marked
                  ⟨second, hsecond⟩ :=
            Subtype.ext heq
          have hsource :=
            (definition514NonrootLineNormalizationEquiv marked).injective
              htarget
          exact congrArg Subtype.val hsource }

@[simp] theorem definition514QNormalizedLabeling_apply_root
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (line : marked.molecule.1.data.incidence.Line)
    (hline : marked.molecule.1.data.layers.IsRootLine line) :
    definition514QNormalizedLabeling marked line =
      marked.molecule.1.labels line := by
  simp [definition514QNormalizedLabeling, hline]

@[simp] theorem definition514QNormalizedLabeling_apply_nonroot
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (line : marked.molecule.1.data.incidence.Line)
    (hline : ¬ marked.molecule.1.data.layers.IsRootLine line) :
    definition514QNormalizedLabeling marked line =
      (definition514NonrootLineNormalizationEquiv marked
        ⟨line, hline⟩).1 := by
  simp [definition514QNormalizedLabeling, hline]

/-- The normalized labeled molecule changes only the labeling field. -/
def definition514QNormalizedLabeledMolecule
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    LabeledMolecule where
  data := marked.molecule.1.data
  wellFormed := marked.molecule.1.wellFormed
  labels := definition514QNormalizedLabeling marked

@[simp] theorem definition514QNormalizedLabeledMolecule_data
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514QNormalizedLabeledMolecule marked).data =
      marked.molecule.1.data :=
  rfl

theorem definition514QNormalizedLabeledMolecule_rootLabelSet
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514QNormalizedLabeledMolecule marked).labels.rootLabelSet
        (definition514QNormalizedLabeledMolecule marked).data.layers = Q := by
  have hrootSet := definition57ExactFAtRoot_rootLabelSet_eq marked.molecule
  ext label
  simp only [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, hroot, hlabel⟩
    have hold : marked.molecule.1.labels line = label :=
      (definition514QNormalizedLabeling_apply_root marked line hroot).symm.trans
        hlabel
    have : label ∈ marked.molecule.1.labels.rootLabelSet
        marked.molecule.1.data.layers :=
      (marked.molecule.1.labels.mem_rootLabelSet
        marked.molecule.1.data.layers label).mpr ⟨line, hroot, hold⟩
    simpa only [hrootSet] using this
  · intro hlabel
    have hlabelRoot : label ∈ marked.molecule.1.labels.rootLabelSet
        marked.molecule.1.data.layers := by
      simpa only [hrootSet] using hlabel
    obtain ⟨line, hroot, hold⟩ :=
      (marked.molecule.1.labels.mem_rootLabelSet
        marked.molecule.1.data.layers label).mp hlabelRoot
    refine ⟨line, hroot, ?_⟩
    exact (definition514QNormalizedLabeling_apply_root marked line hroot).trans
      hold

theorem definition514QNormalizedLabeledMolecule_nonrootLabelSet
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514QNormalizedLabeledMolecule marked).labels.nonrootLabelSet
        (definition514QNormalizedLabeledMolecule marked).data.layers =
      definition514CanonicalNonrootLabelSet Q
        marked.molecule.1.data.layers.nonrootLineNumber := by
  ext label
  simp only [LineLabeling.mem_nonrootLabelSet]
  constructor
  · rintro ⟨line, hline, hlabel⟩
    have hmem :=
      (definition514NonrootLineNormalizationEquiv marked
        ⟨line, hline⟩).2
    have hvalue :
        (definition514NonrootLineNormalizationEquiv marked
          ⟨line, hline⟩).1 = label :=
      (definition514QNormalizedLabeling_apply_nonroot marked line hline).symm.trans
        hlabel
    simpa only [hvalue] using hmem
  · intro hlabel
    let target : Definition514CanonicalNonrootLabel Q
        marked.molecule.1.data.layers.nonrootLineNumber := ⟨label, hlabel⟩
    obtain ⟨line, hline⟩ :=
      (definition514NonrootLineNormalizationEquiv marked).surjective target
    refine ⟨line.1, line.2, ?_⟩
    have hvalue := congrArg Subtype.val hline
    exact (definition514QNormalizedLabeling_apply_nonroot
      marked line.1 line.2).trans (by simpa [target] using hvalue)

theorem definition514QNormalizedLabeledMolecule_labelSet
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514QNormalizedLabeledMolecule marked).labels.labelSet =
      Q ∪ definition514CanonicalNonrootLabelSet Q
        marked.molecule.1.data.layers.nonrootLineNumber := by
  let normalized := definition514QNormalizedLabeledMolecule marked
  calc
    normalized.labels.labelSet =
        normalized.labels.rootLabelSet normalized.data.layers ∪
          normalized.labels.nonrootLabelSet normalized.data.layers :=
      (normalized.labels.rootLabelSet_union_nonrootLabelSet
        normalized.data.layers).symm
    _ = _ := by
      rw [definition514QNormalizedLabeledMolecule_rootLabelSet,
        definition514QNormalizedLabeledMolecule_nonrootLabelSet]

/-- Install the arbitrary-`Q` normalized labeling on the exact regular
representative.  All non-label clauses are literally unchanged. -/
def definition514QNormalizedExactFAtRoot
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition57ExactFAtRoot parameters ell Q := by
  refine ⟨definition514QNormalizedLabeledMolecule marked, ?_⟩
  rcases marked.molecule.2 with
    ⟨⟨layerPositive, singleLayer, _rootLabels, componentsContainRoot,
      clustersWithinBounds, clusterForest⟩, componentCap⟩
  exact ⟨⟨layerPositive, singleLayer,
    definition514QNormalizedLabeledMolecule_rootLabelSet marked,
    componentsContainRoot, clustersWithinBounds, clusterForest⟩, componentCap⟩

/-- Transport a literal marking to another injective labeling on the same
line carrier by retaining exactly the previously marked intrinsic lines. -/
def definition514PreviousLabelsUnderLabeling
    {incidence : RawIncidence}
    (source target : LineLabeling incidence ℕ) (H : Finset ℕ) :
    Finset ℕ :=
  (source.linesLabeledBy H).image target

/-- Membership in the transported literal marking is exactly membership of
the same intrinsic line in the source marking. -/
theorem definition514_mem_previousLabelsUnderLabeling_iff
    {incidence : RawIncidence}
    (source target : LineLabeling incidence ℕ) (H : Finset ℕ)
    (line : incidence.Line) :
    target line ∈ definition514PreviousLabelsUnderLabeling source target H ↔
      source line ∈ H := by
  rw [definition514PreviousLabelsUnderLabeling, Finset.mem_image]
  constructor
  · rintro ⟨other, hother, heq⟩
    have hline : other = line := target.injective heq
    have hold : source other ∈ H :=
      (source.mem_linesLabeledBy H other).mp hother
    simpa only [hline] using hold
  · intro hline
    refine ⟨line, (source.mem_linesLabeledBy H line).mpr hline, rfl⟩

/-- Every transported marked label is still a particle label of the target
labeling. -/
theorem definition514PreviousLabelsUnderLabeling_subset_labelSet
    {incidence : RawIncidence}
    (source target : LineLabeling incidence ℕ) (H : Finset ℕ) :
    definition514PreviousLabelsUnderLabeling source target H ⊆
      target.labelSet := by
  intro label hlabel
  obtain ⟨line, _, rfl⟩ :=
    Finset.mem_image.mp (by
      simpa only [definition514PreviousLabelsUnderLabeling] using hlabel)
  exact (target.mem_labelSet (target line)).mpr ⟨line, rfl⟩

/-- The arbitrary-`Q` normalization of a marked representative.  Its marked
label set is the image of precisely the originally marked intrinsic lines. -/
def definition514QNormalizedMarkedExactFAtRoot
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedExactFAtRoot parameters ell Q where
  molecule := definition514QNormalizedExactFAtRoot marked
  previousLabels := definition514PreviousLabelsUnderLabeling
    marked.molecule.1.labels
    (definition514QNormalizedExactFAtRoot marked).1.labels
    marked.previousLabels
  previousLabels_subset :=
    definition514PreviousLabelsUnderLabeling_subset_labelSet _ _ _

/-- The normalized marked representative has the canonical arbitrary-`Q`
complete label set. -/
theorem definition514QNormalizedMarkedExactFAtRoot_isNormalized
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514QNormalizedLabelSet
      (definition514QNormalizedMarkedExactFAtRoot marked) := by
  exact definition514QNormalizedLabeledMolecule_labelSet marked

/-- Identity on molecule data witnesses simultaneous transport of the
marking to the normalized labeling. -/
def definition514QNormalizationMarkedIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedExactFAtRootIso marked
      (definition514QNormalizedMarkedExactFAtRoot marked) where
  moleculeIso := {
    dataIso := MoleculeDataIso.refl marked.molecule.1.data
    rootLabel_map := fun line hroot ↦ by
      change definition514QNormalizedLabeling marked line =
        marked.molecule.1.labels line
      exact definition514QNormalizedLabeling_apply_root marked line hroot }
  previous_mem_map := fun line ↦ by
    change
      (definition514QNormalizedExactFAtRoot marked).1.labels line ∈
          definition514PreviousLabelsUnderLabeling
            marked.molecule.1.labels
            (definition514QNormalizedExactFAtRoot marked).1.labels
            marked.previousLabels ↔
        marked.molecule.1.labels line ∈ marked.previousLabels
    exact definition514_mem_previousLabelsUnderLabeling_iff _ _ _ _

/-! ## The finite marked non-root orbit -/

/-- A root-fixing line permutation preserves the arbitrary-root exact regular
predicate, because only the injective labeling changes. -/
def definition514ExactFAtRootRelabelByNonrootPermutation
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q)
    (permutation : NonrootLinePermutation M.1) :
    Definition57ExactFAtRoot parameters ell Q := by
  refine ⟨M.1.relabelByNonrootPermutation permutation, ?_⟩
  rcases M.2 with
    ⟨⟨layerPositive, singleLayer, rootLabels, componentsContainRoot,
      clustersWithinBounds, clusterForest⟩, componentCap⟩
  exact ⟨⟨layerPositive, singleLayer,
    (relabelByNonrootPermutation_rootLabelSet M.1 permutation).trans rootLabels,
    componentsContainRoot, clustersWithinBounds, clusterForest⟩, componentCap⟩

/-- Relabel a marked object while retaining its marked intrinsic lines.  The
literal natural-number set representing those lines changes with the orbit
term. -/
def definition514MarkedRelabelByNonrootPermutation
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (permutation : NonrootLinePermutation marked.molecule.1) :
    Definition514MarkedExactFAtRoot parameters ell Q where
  molecule := definition514ExactFAtRootRelabelByNonrootPermutation
    marked.molecule permutation
  previousLabels := definition514PreviousLabelsUnderLabeling
    marked.molecule.1.labels
    (marked.molecule.1.relabelByNonrootPermutation permutation).labels
    marked.previousLabels
  previousLabels_subset :=
    definition514PreviousLabelsUnderLabeling_subset_labelSet _ _ _

/-- Relabeling a marked object preserves marked-line membership pointwise on
the fixed intrinsic carrier. -/
theorem definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (permutation : NonrootLinePermutation marked.molecule.1)
    (line : marked.molecule.1.data.incidence.Line) :
    (definition514MarkedRelabelByNonrootPermutation marked permutation).molecule.1.labels
          line ∈
        (definition514MarkedRelabelByNonrootPermutation marked permutation).previousLabels ↔
      marked.molecule.1.labels line ∈ marked.previousLabels := by
  exact definition514_mem_previousLabelsUnderLabeling_iff _ _ _ _

/-- The identity data isomorphism gives the exact marked transport to every
finite orbit term. -/
def definition514MarkedRelabelByNonrootPermutationIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (permutation : NonrootLinePermutation marked.molecule.1) :
    Definition514MarkedExactFAtRootIso marked
      (definition514MarkedRelabelByNonrootPermutation marked permutation) where
  moleculeIso := marked.molecule.1.relabelByNonrootPermutationIso permutation
  previous_mem_map := fun line ↦ by
    change
      (definition514MarkedRelabelByNonrootPermutation marked permutation).molecule.1.labels
          ((RawIncidenceIso.refl marked.molecule.1.data.incidence).lineEquiv
            line) ∈
        (definition514MarkedRelabelByNonrootPermutation marked permutation).previousLabels ↔
      marked.molecule.1.labels line ∈ marked.previousLabels
    rw [RawIncidenceIso.refl_lineEquiv_apply]
    exact definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
      marked permutation line

/-! ## Reindexing normalized marked orbits -/

/-- Two arbitrary-`Q` normalized representatives related by a marked
Definition-3.3 isomorphism have the same complete finite label set. -/
theorem Definition514MarkedExactFAtRootIso.labelSet_eq_of_qNormalized
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target) :
    target.molecule.1.labels.labelSet =
      source.molecule.1.labels.labelSet := by
  rw [targetNormalized, sourceNormalized,
    iso.moleculeIso.dataIso.nonrootLineNumber_eq]

/-- The exact finite equivalence which reindexes the two normalized marked
non-root permutation orbits. -/
noncomputable def Definition514MarkedExactFAtRootIso.normalizedOrbitEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target) :
    NonrootLinePermutation source.molecule.1 ≃
      NonrootLinePermutation target.molecule.1 :=
  iso.moleculeIso.remark513NonrootLinePermutationEquiv
    (iso.labelSet_eq_of_qNormalized sourceNormalized targetNormalized)

/-- The all-label-preserving molecule isomorphism between corresponding
normalized orbit terms. -/
def Definition514MarkedExactFAtRootIso.normalizedOrbitTermPhysicalIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    (permutation : NonrootLinePermutation source.molecule.1) :
    PhysicalLabeledMoleculeIso
      (definition514MarkedRelabelByNonrootPermutation source permutation).molecule.1
      ((definition514MarkedRelabelByNonrootPermutation target
        (iso.normalizedOrbitEquiv sourceNormalized targetNormalized
          permutation)).molecule.1) :=
  iso.moleculeIso.relabeledPhysicalIso
    (iso.labelSet_eq_of_qNormalized sourceNormalized targetNormalized)
    permutation

/-- Corresponding terms in the reindexed orbits preserve every physical
label, every marked intrinsic line, and hence the complete within-component
label order required by Definition 5.7(2c). -/
def Definition514MarkedExactFAtRootIso.normalizedOrbitTermOrderIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    (permutation : NonrootLinePermutation source.molecule.1) :
    Definition514MarkedOrderPreservingIso
      (definition514MarkedRelabelByNonrootPermutation source permutation)
      (definition514MarkedRelabelByNonrootPermutation target
        (iso.normalizedOrbitEquiv sourceNormalized targetNormalized
          permutation)) := by
  let targetPermutation :=
    iso.normalizedOrbitEquiv sourceNormalized targetNormalized permutation
  let physical := iso.normalizedOrbitTermPhysicalIso
    sourceNormalized targetNormalized permutation
  let markedTransport : Definition514MarkedExactFAtRootIso
      (definition514MarkedRelabelByNonrootPermutation source permutation)
      (definition514MarkedRelabelByNonrootPermutation target
        targetPermutation) := {
    moleculeIso := physical.toLabeledMoleculeIso
    previous_mem_map := fun line ↦ by
      have htarget :=
        definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
          target targetPermutation
          (iso.moleculeIso.dataIso.incidenceIso.lineEquiv line)
      have hsource :=
        definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
          source permutation line
      exact htarget.trans ((iso.previous_mem_map line).trans hsource.symm) }
  refine { markedIso := markedTransport, order_within_component := ?_ }
  intro first second _hsame hlt
  have hsecond := physical.label_map second
  have hfirst := physical.label_map first
  change
    (definition514MarkedRelabelByNonrootPermutation target targetPermutation).molecule.1.labels
        (physical.dataIso.incidenceIso.lineEquiv second) <
      (definition514MarkedRelabelByNonrootPermutation target targetPermutation).molecule.1.labels
        (physical.dataIso.incidenceIso.lineEquiv first)
  rw [hsecond, hfirst]
  exact hlt

/-! ## A coherent family of marked cumulants -/

/-- An explicit sufficient relabeling-coherence premise for the cumulants.
It is stronger than the carrierwise symmetry asserted in Proposition 5.16:
it also records the cross-carrier consistency suggested by Remark 5.17.
Values live on their literal finite label carriers; no carrier is replaced
by a cardinality, and the separate normalization `E_∅ = 1` is not encoded. -/
structure Definition514RelabelingCoherentCumulant (d : ℕ) where
  value : ∀ H : Finset ℕ, ({label : ℕ // label ∈ H} →
    Boltzmann.PhasePoint d) → ℝ
  natural : ∀ {source target : Finset ℕ}
      (equiv : {label : ℕ // label ∈ source} ≃
        {label : ℕ // label ∈ target})
      (z : {label : ℕ // label ∈ target} → Boltzmann.PhasePoint d),
    value target z = value source (fun label ↦ z (equiv label))

/-- A coherent cumulant is exactly the explicit pullback required by the
C607 covariance theorem for every marked order-preserving isomorphism. -/
theorem Definition514RelabelingCoherentCumulant.value_eq_pullback
    {d : ℕ} (cumulant : Definition514RelabelingCoherentCumulant d)
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target) :
    cumulant.value target.previousLabels =
      iso.pullbackCumulant d (cumulant.value source.previousLabels) := by
  funext z
  exact cumulant.natural iso.previousLabelEquiv z

/-! ## The actual dependent finite average -/

/-- The equation-(5.42) scalar weight without storing an integrability proof.
Lebesgue integration is defined for every integrand; an integrability proof is
needed only when invoking the C607 change-of-variables theorem. -/
noncomputable def definition514MarkedEquation542UncheckedPenroseWeight
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ) :
    Definition514RootLabelConfiguration d Q → ℝ :=
  fun z ↦
    associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule marked)
          (definition514MarkedEquation542Input d marked fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              marked.molecule.1.data)
            (definition514RootConfigurationOfLabels d marked z, nonroot))

/-- The unchecked scalar is definitionally the C607 checked scalar for every
supplied integrability certificate. -/
theorem definition514MarkedEquation542UncheckedPenroseWeight_eq_checked
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (integrable : Definition514MarkedEquation542Integrable
      penrose marked fA EH) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose marked epsilon
        fA EH =
      definition514MarkedEquation542PenroseWeight penrose marked epsilon fA EH
        integrable :=
  rfl

/-- Exact analytic domain needed for every term of one finite marked orbit.
This carries only integrability proofs; it contains no covariance equation. -/
def Definition514MarkedOrbitIntegrable
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d) : Prop :=
  ∀ permutation : NonrootLinePermutation marked.molecule.1,
    Definition514MarkedEquation542Integrable penrose
      (definition514MarkedRelabelByNonrootPermutation marked permutation) fA
      (cumulant.value
        (definition514MarkedRelabelByNonrootPermutation marked permutation).previousLabels)

/-- The finite marked Remark-5.13 orbit sum, retaining the exact marked set,
joint cumulant, Penrose operator, non-root integral, and fixed `Q` output. -/
noncomputable def definition514MarkedEquation542OrbitSum
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d) :
    Definition514RootLabelConfiguration d Q → ℝ :=
  fun z ↦
    ∑ permutation : NonrootLinePermutation marked.molecule.1,
      definition514MarkedEquation542UncheckedPenroseWeight penrose
        (definition514MarkedRelabelByNonrootPermutation marked permutation)
        epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked permutation).previousLabels)
        z

/-- The normalized marked orbit average with the exact factorial denominator
of Remark 5.13. -/
noncomputable def definition514MarkedEquation542OrbitAverage
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d) :
    Definition514RootLabelConfiguration d Q → ℝ :=
  fun z ↦
    definition514MarkedEquation542OrbitSum penrose marked epsilon fA
        cumulant z /
      (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ)

/-- The marked orbit sum is independent of the chosen arbitrary-`Q`
normalized representative.  The proof reindexes the finite permutation type
and applies the already proved C607 weight covariance to the explicit
all-label-preserving isomorphism of each pair of orbit terms. -/
theorem definition514MarkedEquation542OrbitSum_eq_of_normalized_iso
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (sourceIntegrable : Definition514MarkedOrbitIntegrable
      penrose source fA cumulant)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitSum penrose target epsilon fA
        cumulant z =
      definition514MarkedEquation542OrbitSum penrose source epsilon fA
        cumulant z := by
  let orbitEquiv :=
    iso.normalizedOrbitEquiv sourceNormalized targetNormalized
  unfold definition514MarkedEquation542OrbitSum
  rw [← Equiv.sum_comp orbitEquiv]
  apply Finset.sum_congr rfl
  intro permutation _
  let orderIso := iso.normalizedOrbitTermOrderIso
    sourceNormalized targetNormalized permutation
  have hcumulant := cumulant.value_eq_pullback orderIso
  have hweight := orderIso.markedEquation542PenroseWeight_natural equation515
    epsilon fA
    (cumulant.value
      (definition514MarkedRelabelByNonrootPermutation source permutation).previousLabels)
    (sourceIntegrable permutation) z
  rw [hcumulant]
  exact hweight

/-- Division by the exact non-root factorial preserves normalized-orbit
representative independence. -/
theorem definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (sourceIntegrable : Definition514MarkedOrbitIntegrable
      penrose source fA cumulant)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage penrose target epsilon fA
        cumulant z =
      definition514MarkedEquation542OrbitAverage penrose source epsilon fA
        cumulant z := by
  unfold definition514MarkedEquation542OrbitAverage
  rw [definition514MarkedEquation542OrbitSum_eq_of_normalized_iso iso
    sourceNormalized targetNormalized equation515 epsilon fA cumulant
    sourceIntegrable z]
  rw [iso.moleculeIso.dataIso.nonrootLineNumber_eq]

/-- The chosen arbitrary-`Q` normalization followed by the finite marked
orbit average.  Unlike a raw weight, this is now ready for descent through
the coarse marked C599 relation. -/
noncomputable def definition514MarkedEquation542NormalizedOrbitAverage
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d) :
    Definition514RootLabelConfiguration d Q → ℝ :=
  definition514MarkedEquation542OrbitAverage penrose
    (definition514QNormalizedMarkedExactFAtRoot marked) epsilon fA cumulant

/-- Normalizing two coarsely equivalent marked representatives produces an
explicit marked isomorphism between the normalized representatives. -/
def Definition514MarkedExactFAtRootIso.qNormalizedIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Definition514MarkedExactFAtRootIso
      (definition514QNormalizedMarkedExactFAtRoot source)
      (definition514QNormalizedMarkedExactFAtRoot target) :=
  (definition514QNormalizationMarkedIso source).symm.trans
    (iso.trans (definition514QNormalizationMarkedIso target))

/-- The normalized orbit average is genuinely independent of the original
marked representative, even when its non-root labels and finite carriers are
renamed by the coarse C599 relation. -/
theorem definition514MarkedEquation542NormalizedOrbitAverage_eq_of_iso
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (sourceIntegrable : Definition514MarkedOrbitIntegrable penrose
      (definition514QNormalizedMarkedExactFAtRoot source) fA cumulant)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542NormalizedOrbitAverage penrose target epsilon
        fA cumulant z =
      definition514MarkedEquation542NormalizedOrbitAverage penrose source
        epsilon fA cumulant z := by
  exact definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso
    iso.qNormalizedIso
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized source)
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized target)
    equation515 epsilon fA cumulant sourceIntegrable z

/-- Uniform analytic well-definedness for the finite orbit attached to every
marked representative.  This is the sole analytic premise of the quotient
lift below; it asserts no relabeling or class equality. -/
def Definition514MarkedNormalizedOrbitIntegrable
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d) : Prop :=
  ∀ marked : Definition514MarkedExactFAtRoot parameters ell Q,
    Definition514MarkedOrbitIntegrable penrose
      (definition514QNormalizedMarkedExactFAtRoot marked) fA cumulant

/-- The marked, normalized, finite Remark-5.13 average descended to the
coarse C599 class.  The descent is legal only after the orbit reindexing;
there is deliberately no corresponding lift of a raw equation-(5.42) weight. -/
noncomputable def definition514MarkedEquation542ClassOrbitAverage
    {d : ℕ} (parameters : Definition57Parameters) (ell : ℕ)
    (Q : Finset ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant) :
    Definition514MarkedExactFAtRootClass parameters ell Q →
      Definition514RootLabelConfiguration d Q → ℝ :=
  Quotient.lift
    (fun marked ↦ definition514MarkedEquation542NormalizedOrbitAverage
      penrose marked epsilon fA cumulant)
    (by
      intro source target equivalent
      funext z
      obtain ⟨iso⟩ := equivalent
      exact (definition514MarkedEquation542NormalizedOrbitAverage_eq_of_iso
        iso equation515 epsilon fA cumulant (integrable source) z).symm)

/-- On a displayed representative, the descended class value is exactly its
arbitrary-`Q` normalized finite orbit average. -/
@[simp] theorem definition514MarkedEquation542ClassOrbitAverage_mk
    {d : ℕ} (parameters : Definition57Parameters) (ell : ℕ)
    (Q : Finset ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant integrable
        (definition514MarkedExactFAtRootClass parameters ell Q marked) =
      definition514MarkedEquation542NormalizedOrbitAverage penrose marked
        epsilon fA cumulant :=
  rfl

/-- The orbit denominator is exactly the cardinality of the finite root-fixing
permutation carrier, including the zero-nonroot case. -/
theorem definition514MarkedEquation542OrbitAverage_eq_sum_div_card
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage penrose marked epsilon fA
        cumulant z =
      definition514MarkedEquation542OrbitSum penrose marked epsilon fA
          cumulant z /
        (Fintype.card (NonrootLinePermutation marked.molecule.1) : ℝ) := by
  rw [definition514MarkedEquation542OrbitAverage,
    NonrootLinePermutation.card]

/-- The same denominator in the exact notation of Remark 5.13,
`(|M|_p - |Q|)!`; at `Q = [s]` this is `(|M|_p - s)!`. -/
theorem definition514MarkedEquation542OrbitAverage_eq_sum_div_particle_sub_rootCard
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage penrose marked epsilon fA
        cumulant z =
      definition514MarkedEquation542OrbitSum penrose marked epsilon fA
          cumulant z /
        ((marked.molecule.1.data.incidence.particleLineNumber - Q.card).factorial :
          ℝ) := by
  rw [definition514MarkedEquation542OrbitAverage,
    definition514ExactFAtRoot_nonrootLineNumber_eq_particle_sub_rootCard]

end

end Boltzmann.HardSphere
