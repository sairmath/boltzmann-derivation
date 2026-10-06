module

public import Boltzmann.Estimates.Section15QuantitativeCountReader

/-!
# Section 15 count, step S3: a reduced code that pays only for `ρ'` and `κ`

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 assuming Proposition 15.1:

* "Define `ρ` as in (7.1), but only summing `s_{ℓ'}` and `R_{ℓ'}` for
  `ℓ' ≤ ℓ − 1`. Define also `κ` to be the number of root particle lines that
  have an atom in `M_ℓ`."
* "`M_ℓ` ... equals `s − κ` empty ends (with fixed labels) plus a graph,
  which equals a tree plus `ρ(M_ℓ) ≤ 2Γ` edges. Note also that the `κ` root
  particles have fixed labels and must be identified in the graph."

and Proposition 7.2, Part 2 of its proof (printed page 63).

The existing complete code stores a label for every terminal root slot,
including the interchangeable empty top slots, so it pays `|log ε|^{C s}`.
This module replaces that coordinate by the labels of the non-isolated top
roots only. Their number is at most `κ + ρ'`. The labels of the isolated
empty top roots are then fixed canonically: the representative is relabeled
by the step-S2 permutation so that its isolated slots carry a canonical
bijection onto the remaining labels. Two reduced codes are equal only if
the canonical representatives have equal complete codes; the existing
recovery then gives a gain-preserving isomorphism.

Proved here: the definitions of `ρ'` (`truncationLowerRho`, with the
corrected `H₀` count `initialSupportParticleNumber`) and `κ`
(`truncationTopKappa`), the reduced carrier `KappaCountCarrier`, the reduced
reader, and its injectivity up to the gain-preserving Definition 3.3
equivalence (`kappaReader_equivalent`).

Nonclaims: no cardinality bound is proved in this module; nothing about
Proposition 6.3, equation (3.20) or FRONT's positive-layer carrier is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeCount

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
open Section6InitialGainFiniteCode Section6InitialGainCodeRecovery
open Section6InitialGainPackedRecovery
open scoped BigOperators

noncomputable section

/-! ## The page-178 numerical parameters -/

/-- Page 178: equation (7.1) with `s_{ℓ'}` and `R_{ℓ'}` summed only over the
layers below the top. The `ℓ' = 0` term is the corrected `|H₀|`, counting
real initial links and isolated initial gains. -/
def truncationLowerRho (source : InitialGainMolecule) : ℕ :=
  source.initialSupportParticleNumber +
    ∑ layer ∈ Finset.univ.erase source.molecule.data.layers.bounds.top,
      (source.molecule.layerCrossingNumber layer +
        (source.molecule.layerRecollisionNumber layer).toNat)

/-- Page 178: `κ`, the number of root particle lines with an atom in `M_ℓ`. -/
def truncationTopKappa (source : InitialGainMolecule) : ℕ :=
  (source.molecule.data.layers.rootLines.filter fun line =>
    source.molecule.data.incidence.LineIntersectsAtomSet
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line).card

/-- The full corrected (7.1) splits as `ρ' + s_ℓ + R_ℓ`. -/
theorem definition71Rho_eq_truncationLowerRho (source : InitialGainMolecule) :
    source.definition71Rho = truncationLowerRho source +
      source.molecule.layerCrossingNumber source.molecule.data.layers.bounds.top +
      (source.molecule.layerRecollisionNumber source.molecule.data.layers.bounds.top).toNat := by
  unfold InitialGainMolecule.definition71Rho truncationLowerRho
  have crossing := (Finset.sum_erase_add Finset.univ
    (fun layer => source.molecule.layerCrossingNumber layer)
    (Finset.mem_univ source.molecule.data.layers.bounds.top)).symm
  have rank := (Finset.sum_erase_add Finset.univ
    (fun layer => (source.molecule.layerRecollisionNumber layer).toNat)
    (Finset.mem_univ source.molecule.data.layers.bounds.top)).symm
  rw [crossing, rank, Finset.sum_add_distrib]
  ring

/-! ## Profiles and complete codes split at the top layer -/

/-- Numerical profiles: per-layer atoms, ranks and crossings, and `s₀`, with
the lower part of (7.1) equal to `ρ'`, the top crossing equal to `s` and the
top rank at most `cap`. -/
abbrev KappaProfile {L : ℕ} (ell : PositiveCumulantLayerIndex L) (m rhoPrime s cap : ℕ) :=
  {p : (PositiveCumulantLayerIndex ell.1 → ℕ) × (PositiveCumulantLayerIndex ell.1 → ℕ) ×
      (PositiveCumulantLayerIndex ell.1 → ℕ) × ℕ //
    (∑ k, p.1 k) = m ∧
      p.2.2.2 + (∑ k ∈ Finset.univ.erase (proposition72LastLayer ell), p.2.1 k) +
        (∑ k ∈ Finset.univ.erase (proposition72LastLayer ell), p.2.2.1 k) = rhoPrime ∧
      p.2.2.1 (proposition72LastLayer ell) = s ∧ p.2.1 (proposition72LastLayer ell) ≤ cap}

/-- The existing complete packed code over such a profile. -/
abbrev KappaFullCode {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (m rhoPrime s cap P : ℕ) (H : Finset ℕ) :=
  Σ p : KappaProfile ell m rhoPrime s cap,
    Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      p.1.1 p.1.2.1 p.1.2.2.1 P (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) p.1.2.2.2 H

/-- The empty lines of the fixed representative of a realized code: owners
of its empty edges. -/
def emptySlots (code : Proposition72RealizedIncidenceCode) : Finset code.Line :=
  (Finset.univ.filter fun edge : code.presentation.molecule.data.incidence.Edge =>
      code.presentation.molecule.data.incidence.edgeForm edge = .emptyEnd).image
    code.presentation.molecule.data.incidence.lineOfEdge

/-- The reduced code data over a profile: every layer code (the top one with
its prescribed empty count), root subsets with all empty top slots among the
top roots, matchings, the packed initial slot, and only a bounded partial
top-label graph. -/
abbrev KappaCodeData {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (m R s : PositiveCumulantLayerIndex ell.1 → ℕ) (P s0 : ℕ) (H : Finset ℕ)
    (topEmpty labelCap : ℕ) :=
  Σ codes : {codes : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1) m R s P //
      (codes (proposition72LastLayer ell)).1.2.1 = topEmpty},
    {roots : ∀ k, Proposition72RootSubsetChoices (codes.1 k).realized (s k) //
        emptySlots (codes.1 (proposition72LastLayer ell)).realized ⊆
          (roots (proposition72LastLayer ell)).1} ×
    (∀ boundary : Proposition72CodeInterface ell, Proposition72MatchingGraphChoices
        (codes.1 (proposition72InterfaceLower ell boundary)).realized.Line
        (codes.1 (proposition72InterfaceUpper ell boundary)).realized.Line
        (s (proposition72InterfaceLower ell boundary))) ×
    Proposition72CanonicalInitialLinkChoices (codes.1 (proposition72FirstLayer ell)).realized s0 ×
    {graph : Finset ((codes.1 (proposition72LastLayer ell)).realized.Line × ℕ) //
        graph ⊆ Finset.univ ×ˢ H ∧ graph.card ≤ labelCap}

/-- The finite carrier counted for fixed `|M| = m`, `ρ'`, `κ` and roots `H`. -/
abbrev KappaCountCarrier {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (m rhoPrime kappa cap P : ℕ) (H : Finset ℕ) :=
  Σ p : KappaProfile ell m rhoPrime H.card cap,
    KappaCodeData ell p.1.1 p.1.2.1 p.1.2.2.1 P p.1.2.2.2 H (H.card - kappa) (kappa + rhoPrime)

/-! ## A canonical pairing read through slot indices -/

/-- The numerical index of a code slot. -/
def slotIndex {code : Proposition72RealizedIncidenceCode} (x : code.Line) : ℕ := x.val.val

theorem slotIndex_injective {code : Proposition72RealizedIncidenceCode} :
    Function.Injective (slotIndex (code := code)) := by
  intro first second same
  cases first with
  | mk first =>
    cases second with
    | mk second =>
      exact congrArg Identity.mk (Fin.ext same)

/-- A slot-label pair read through the slot index. -/
def slotPair {code : Proposition72RealizedIncidenceCode} (pair : code.Line × ℕ) : ℕ × ℕ :=
  (slotIndex pair.1, pair.2)

theorem slotPair_injective {code : Proposition72RealizedIncidenceCode} :
    Function.Injective (slotPair (code := code)) := by
  intro first second same
  have slots := congrArg Prod.fst same
  have labels := congrArg Prod.snd same
  exact Prod.ext (slotIndex_injective slots) labels

/-- A fixed bijection between two equinumerous finite sets of naturals; it
depends only on the two sets. -/
def canonicalBijection (I J : Finset ℕ) (same : I.card = J.card) :
    {n // n ∈ I} ≃ {j // j ∈ J} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, same])

/-- The graph of the canonical bijection, empty when the cardinalities differ. -/
def canonicalIndexPairing (I J : Finset ℕ) : Finset (ℕ × ℕ) :=
  if same : I.card = J.card then
    I.attach.image fun n => (n.1, (canonicalBijection I J same n).1)
  else ∅

theorem canonicalIndexPairing_subset (I J : Finset ℕ) :
    canonicalIndexPairing I J ⊆ I ×ˢ J := by
  unfold canonicalIndexPairing
  split_ifs with same
  · intro pair member
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_product.mpr ⟨n.2, (canonicalBijection I J same n).2⟩
  · exact Finset.empty_subset _

/-- The canonical pairing of code slots with labels, read through slot
indices. It depends only on the two finite sets. -/
def canonicalPairing {code : Proposition72RealizedIncidenceCode} (I : Finset code.Line)
    (J : Finset ℕ) : Finset (code.Line × ℕ) :=
  (I ×ˢ J).filter fun pair => slotPair pair ∈ canonicalIndexPairing (I.image slotIndex) J

theorem image_canonicalPairing {code : Proposition72RealizedIncidenceCode}
    (I : Finset code.Line) (J : Finset ℕ) :
    (canonicalPairing I J).image slotPair = canonicalIndexPairing (I.image slotIndex) J := by
  ext pair
  constructor
  · intro member
    obtain ⟨original, originalMember, rfl⟩ := Finset.mem_image.mp member
    exact (Finset.mem_filter.mp originalMember).2
  · intro member
    obtain ⟨indexMember, labelMember⟩ :=
      Finset.mem_product.mp (canonicalIndexPairing_subset _ _ member)
    obtain ⟨slot, slotMember, named⟩ := Finset.mem_image.mp indexMember
    have image : slotPair (slot, pair.2) = pair := by
      change (slotIndex slot, pair.2) = pair
      rw [named]
    refine Finset.mem_image.mpr ⟨(slot, pair.2), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨slotMember, labelMember⟩, ?_⟩, image⟩
    rw [image]
    exact member

/-! ## Reduction of a complete code -/

section Reduction

variable {L : ℕ} {ell : PositiveCumulantLayerIndex L}
variable {m rhoPrime kappa cap P : ℕ} {H : Finset ℕ}

/-- Forget the complete terminal label graph, keeping a partial one. -/
def reduceCode (x : KappaFullCode ell m rhoPrime H.card cap P H)
    (graph : Finset ((x.2.1 (proposition72LastLayer ell)).realized.Line × ℕ))
    (topEmpty : (x.2.1 (proposition72LastLayer ell)).1.2.1 = H.card - kappa)
    (emptyRoots : emptySlots (x.2.1 (proposition72LastLayer ell)).realized ⊆
      (x.2.2.1 (proposition72LastLayer ell)).1)
    (graphSub : graph ⊆ Finset.univ ×ˢ H) (graphCard : graph.card ≤ kappa + rhoPrime) :
    KappaCountCarrier ell m rhoPrime kappa cap P H :=
  ⟨x.1, ⟨⟨x.2.1, topEmpty⟩, ⟨x.2.2.1, emptyRoots⟩, x.2.2.2.1, x.2.2.2.2.1,
    ⟨graph, graphSub, graphCard⟩⟩⟩

/-- The complete terminal label graph is the partial graph together with
the canonical pairing of the remaining top root slots and labels. -/
def IsCanonicalLabels (x : KappaFullCode ell m rhoPrime H.card cap P H)
    (graph : Finset ((x.2.1 (proposition72LastLayer ell)).realized.Line × ℕ)) : Prop :=
  (x.2.2.2.2.2).1 = graph ∪ canonicalPairing
    ((x.2.2.1 (proposition72LastLayer ell)).1 \ graph.image Prod.fst) (H \ graph.image Prod.snd)

/-- Canonical complete codes with equal reductions are equal. -/
theorem eq_of_reduceCode_eq (x y : KappaFullCode ell m rhoPrime H.card cap P H)
    (graphX : Finset ((x.2.1 (proposition72LastLayer ell)).realized.Line × ℕ))
    (graphY : Finset ((y.2.1 (proposition72LastLayer ell)).realized.Line × ℕ))
    (topEmptyX : (x.2.1 (proposition72LastLayer ell)).1.2.1 = H.card - kappa)
    (topEmptyY : (y.2.1 (proposition72LastLayer ell)).1.2.1 = H.card - kappa)
    (emptyRootsX : emptySlots (x.2.1 (proposition72LastLayer ell)).realized ⊆
      (x.2.2.1 (proposition72LastLayer ell)).1)
    (emptyRootsY : emptySlots (y.2.1 (proposition72LastLayer ell)).realized ⊆
      (y.2.2.1 (proposition72LastLayer ell)).1)
    (graphSubX : graphX ⊆ Finset.univ ×ˢ H) (graphSubY : graphY ⊆ Finset.univ ×ˢ H)
    (graphCardX : graphX.card ≤ kappa + rhoPrime) (graphCardY : graphY.card ≤ kappa + rhoPrime)
    (same : reduceCode x graphX topEmptyX emptyRootsX graphSubX graphCardX =
      reduceCode y graphY topEmptyY emptyRootsY graphSubY graphCardY)
    (canonicalX : IsCanonicalLabels x graphX) (canonicalY : IsCanonicalLabels y graphY) :
    x = y := by
  rcases x with ⟨p, codes, roots, matchings, initial, labels⟩
  rcases y with ⟨q, codes', roots', matchings', initial', labels'⟩
  unfold reduceCode at same
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp same
  have same := eq_of_heq same
  obtain ⟨codesEq, same⟩ := Sigma.mk.inj_iff.mp same
  have codesEq : codes = codes' := congrArg Subtype.val codesEq
  subst codesEq
  have same := eq_of_heq same
  simp only [Prod.mk.injEq] at same
  obtain ⟨rootsEq, matchingsEq, initialEq, graphEq⟩ := same
  have rootsEq : roots = roots' := congrArg Subtype.val rootsEq
  have graphEq : graphX = graphY := congrArg Subtype.val graphEq
  subst rootsEq
  subst matchingsEq
  subst initialEq
  subst graphEq
  have labelsEq : labels = labels' := Subtype.ext (canonicalX.trans canonicalY.symm)
  subst labelsEq
  rfl

end Reduction

/-! ## Top slots, isolated lines and the canonical representative -/

section Molecule

variable {scales : RealScaleSequence} {ell : PositiveCumulantLayerIndex scales.layers}
variable {decorated : InitialGainMolecule} {P : ℕ}
variable (source : TruncationInput ell decorated P)

/-- A line crosses the code's top layer exactly when it is a root line. -/
theorem mem_topCrossing_iff (line : decorated.molecule.data.incidence.Line) :
    line ∈ decorated.molecule.data.layers.linesCrossingAt
        (source.geometry.physicalLayer (proposition72LastLayer ell)) ↔
      decorated.molecule.data.layers.IsRootLine line := by
  rw [source.geometry.physicalLayer_terminal, decorated.molecule.data.layers.mem_linesCrossingAt]
  exact decorated.molecule.data.layers.lineCrossesAt_top_iff_isRootLine line

/-- The canonical top slot of an original line crossing the top layer. -/
def topSlot (line : {line // line ∈ decorated.molecule.data.layers.linesCrossingAt
      (source.geometry.physicalLayer (proposition72LastLayer ell))}) :
    (source.finiteLayerFamily (proposition72LastLayer ell)).realized.Line :=
  (source.finitePresentation (proposition72LastLayer ell)).lines
    (decorated.molecule.data.layerCutLineEquivIdentity
      (source.geometry.physicalLayer (proposition72LastLayer ell))
      ⟨line.1, decorated.molecule.data.layers.linesCrossingAt_subset_linesOccurringAt _ line.2⟩)

theorem topSlot_injective : Function.Injective (topSlot source) := by
  intro first second same
  have cut := (source.finitePresentation (proposition72LastLayer ell)).lines.injective same
  have original := (decorated.molecule.data.layerCutLineEquivIdentity
    (source.geometry.physicalLayer (proposition72LastLayer ell))).injective cut
  exact Subtype.ext (Subtype.mk.inj original)

/-- The complete terminal label graph, indexed by the original top crossings. -/
theorem rootLabelGraph_eq :
    (source.finitePresentation (proposition72LastLayer ell)).rootLabelGraph =
      (decorated.molecule.data.layers.linesCrossingAt
          (source.geometry.physicalLayer (proposition72LastLayer ell))).attach.image
        (fun line => (topSlot source line, decorated.molecule.labels line.1)) := by
  set top := source.geometry.physicalLayer (proposition72LastLayer ell)
  let rootEquiv := decorated.molecule.data.layerCutRootEquivCrossing decorated.molecule.wellFormed
    top (decorated.molecule.data.layerCutInitialLinkCount top)
  ext pair
  simp only [Proposition72PresentationOfCode.rootLabelGraph, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_attach]
  constructor
  · rintro ⟨root, rfl⟩
    refine ⟨rootEquiv root, ?_⟩
    have named : decorated.molecule.data.layerCutLineEquivIdentity top
        ⟨(rootEquiv root).1, decorated.molecule.data.layers.linesCrossingAt_subset_linesOccurringAt
          _ (rootEquiv root).2⟩ = root.1 := by
      change decorated.molecule.data.layerCutLineEquivIdentity top
        ⟨((decorated.molecule.data.layerCutLineEquivIdentity top).symm root.1).1, _⟩ = root.1
      exact (decorated.molecule.data.layerCutLineEquivIdentity top).apply_symm_apply root.1
    have label := decorated.molecule.layerCut_labels_naming top
      ⟨(rootEquiv root).1, decorated.molecule.data.layers.linesCrossingAt_subset_linesOccurringAt
        _ (rootEquiv root).2⟩
    rw [named] at label
    change ((source.finitePresentation (proposition72LastLayer ell)).lines
        (decorated.molecule.data.layerCutLineEquivIdentity top
          ⟨(rootEquiv root).1, _⟩), decorated.molecule.labels (rootEquiv root).1) =
      ((source.finitePresentation (proposition72LastLayer ell)).lines root.1,
        (decorated.molecule.layerCut top).labels root.1)
    rw [named, label]
  · rintro ⟨line, rfl⟩
    refine ⟨rootEquiv.symm line, ?_⟩
    have named : (rootEquiv.symm line).1 = decorated.molecule.data.layerCutLineEquivIdentity top
        ⟨line.1, decorated.molecule.data.layers.linesCrossingAt_subset_linesOccurringAt _ line.2⟩ :=
      rfl
    change ((source.finitePresentation (proposition72LastLayer ell)).lines (rootEquiv.symm line).1,
        (decorated.molecule.layerCut top).labels (rootEquiv.symm line).1) =
      (topSlot source line, decorated.molecule.labels line.1)
    rw [named, decorated.molecule.layerCut_labels_naming]
    rfl

/-- The complete top root subset, indexed by the original top crossings. -/
theorem topRoots_eq :
    (source.finitePresentation (proposition72LastLayer ell)).roots =
      (decorated.molecule.data.layers.linesCrossingAt
        (source.geometry.physicalLayer (proposition72LastLayer ell))).attach.image
          (topSlot source) := by
  set top := source.geometry.physicalLayer (proposition72LastLayer ell)
  let rootEquiv := decorated.molecule.data.layerCutRootEquivCrossing decorated.molecule.wellFormed
    top (decorated.molecule.data.layerCutInitialLinkCount top)
  ext slot
  simp only [Proposition72PresentationOfCode.roots, Finset.mem_image, LayerData.mem_rootLines,
    Finset.mem_attach, true_and]
  constructor
  · rintro ⟨cutLine, root, rfl⟩
    refine ⟨rootEquiv ⟨cutLine, root⟩, ?_⟩
    change (source.finitePresentation (proposition72LastLayer ell)).lines
        (decorated.molecule.data.layerCutLineEquivIdentity top
          ⟨((decorated.molecule.data.layerCutLineEquivIdentity top).symm cutLine).1, _⟩) =
      (source.finitePresentation (proposition72LastLayer ell)).lines cutLine
    congr 1
    exact (decorated.molecule.data.layerCutLineEquivIdentity top).apply_symm_apply cutLine
  · rintro ⟨line, rfl⟩
    exact ⟨(rootEquiv.symm line).1, (rootEquiv.symm line).2, rfl⟩

/-- The code's top crossings are exactly the root lines. -/
theorem topCrossing_eq_rootLines :
    decorated.molecule.data.layers.linesCrossingAt
        (source.geometry.physicalLayer (proposition72LastLayer ell)) =
      decorated.molecule.data.layers.rootLines := by
  ext line
  rw [LayerData.mem_rootLines]
  exact mem_topCrossing_iff source line

include source in
/-- Isolated top roots cross the code's top layer. -/
theorem isolated_mem_topCrossing {line : decorated.molecule.data.incidence.Line}
    (isolated : IsIsolatedTopRootLine decorated line) :
    line ∈ decorated.molecule.data.layers.linesCrossingAt
      (source.geometry.physicalLayer (proposition72LastLayer ell)) :=
  (mem_topCrossing_iff source line).mpr isolated.1

/-- The slot index of an original line; zero off the top crossings. -/
def slotOf (line : decorated.molecule.data.incidence.Line) : ℕ :=
  if member : line ∈ decorated.molecule.data.layers.linesCrossingAt
      (source.geometry.physicalLayer (proposition72LastLayer ell)) then
    slotIndex (topSlot source ⟨line, member⟩)
  else 0

theorem slotOf_of_mem (line : decorated.molecule.data.incidence.Line)
    (member : line ∈ decorated.molecule.data.layers.linesCrossingAt
      (source.geometry.physicalLayer (proposition72LastLayer ell))) :
    slotOf source line = slotIndex (topSlot source ⟨line, member⟩) :=
  dite_eq_left member

theorem slotOf_injOn :
    Set.InjOn (slotOf source)
      (decorated.molecule.data.layers.rootLines : Set decorated.molecule.data.incidence.Line) := by
  intro first firstMember second secondMember same
  have firstCrossing := (mem_topCrossing_iff source first).mpr
    ((decorated.molecule.data.layers.mem_rootLines first).mp (Finset.mem_coe.mp firstMember))
  have secondCrossing := (mem_topCrossing_iff source second).mpr
    ((decorated.molecule.data.layers.mem_rootLines second).mp (Finset.mem_coe.mp secondMember))
  rw [slotOf_of_mem source first firstCrossing, slotOf_of_mem source second secondCrossing] at same
  exact Subtype.mk.inj (topSlot_injective source (slotIndex_injective same))

/-- The isolated top roots. -/
def isoLines (decorated : InitialGainMolecule) : Finset decorated.molecule.data.incidence.Line :=
  decorated.molecule.data.layers.rootLines.filter fun line => IsIsolatedTopRootLine decorated line

theorem mem_isoLines {decorated : InitialGainMolecule}
    {line : decorated.molecule.data.incidence.Line}
    (isolated : IsIsolatedTopRootLine decorated line) : line ∈ isoLines decorated :=
  Finset.mem_filter.mpr ⟨(decorated.molecule.data.layers.mem_rootLines line).mpr isolated.1, isolated⟩

/-- Their slot indices. -/
def isoIndices : Finset ℕ := (isoLines decorated).image (slotOf source)

/-- Their labels. -/
def isoLabels (decorated : InitialGainMolecule) : Finset ℕ :=
  (isoLines decorated).image decorated.molecule.labels

theorem isoIndices_card_eq : (isoIndices source).card = (isoLabels decorated).card := by
  have injective : Set.InjOn (slotOf source)
      (isoLines decorated : Set decorated.molecule.data.incidence.Line) :=
    (slotOf_injOn source).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  unfold isoIndices isoLabels
  rw [Finset.card_image_of_injOn injective,
    Finset.card_image_of_injective _ decorated.molecule.labels.injective]

/-- Isolated lines and their slot indices. -/
def isoLineIndexEquiv :
    {line // IsIsolatedTopRootLine decorated line} ≃ {n // n ∈ isoIndices source} :=
  Equiv.ofBijective
    (fun line => ⟨slotOf source line.1, Finset.mem_image_of_mem _ (mem_isoLines line.2)⟩)
    ⟨fun first second same => Subtype.ext (slotOf_injOn source
        (Finset.mem_coe.mpr ((decorated.molecule.data.layers.mem_rootLines _).mpr first.2.1))
        (Finset.mem_coe.mpr ((decorated.molecule.data.layers.mem_rootLines _).mpr second.2.1))
        (Subtype.mk.inj same)),
      fun index => by
        obtain ⟨line, member, named⟩ := Finset.mem_image.mp index.2
        exact ⟨⟨line, (Finset.mem_filter.mp member).2⟩, Subtype.ext named⟩⟩

theorem isoLineIndexEquiv_apply (line : {line // IsIsolatedTopRootLine decorated line}) :
    (isoLineIndexEquiv source line).1 = slotOf source line.1 := rfl

/-- Isolated lines and their labels. -/
def isoLineLabelEquiv (decorated : InitialGainMolecule) :
    {line // IsIsolatedTopRootLine decorated line} ≃ {label // label ∈ isoLabels decorated} :=
  Equiv.ofBijective
    (fun line => ⟨decorated.molecule.labels line.1, Finset.mem_image_of_mem _ (mem_isoLines line.2)⟩)
    ⟨fun first second same => Subtype.ext (decorated.molecule.labels.injective
        (Subtype.mk.inj same)),
      fun label => by
        obtain ⟨line, member, named⟩ := Finset.mem_image.mp label.2
        exact ⟨⟨line, (Finset.mem_filter.mp member).2⟩, Subtype.ext named⟩⟩

theorem isoLineLabelEquiv_apply (line : {line // IsIsolatedTopRootLine decorated line}) :
    (isoLineLabelEquiv decorated line).1 = decorated.molecule.labels line.1 := rfl

/-- The canonical permutation of the isolated top roots: the isolated line
with slot index `n` receives the canonical label of `n`. -/
def canonicalPerm : Equiv.Perm decorated.molecule.data.incidence.Line :=
  Equiv.Perm.ofSubtype ((isoLineIndexEquiv source).trans
    ((canonicalBijection (isoIndices source) (isoLabels decorated) (isoIndices_card_eq source)).trans
      (isoLineLabelEquiv decorated).symm))

theorem canonicalPerm_of_not_isolated {line : decorated.molecule.data.incidence.Line}
    (notIsolated : ¬ IsIsolatedTopRootLine decorated line) : canonicalPerm source line = line :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ notIsolated

theorem canonicalPerm_support (line : decorated.molecule.data.incidence.Line)
    (moved : canonicalPerm source line ≠ line) : IsIsolatedTopRootLine decorated line := by
  by_contra notIsolated
  exact moved (canonicalPerm_of_not_isolated source notIsolated)

theorem canonicalPerm_of_isolated {line : decorated.molecule.data.incidence.Line}
    (isolated : IsIsolatedTopRootLine decorated line) :
    canonicalPerm source line = (((isoLineIndexEquiv source).trans
      ((canonicalBijection (isoIndices source) (isoLabels decorated) (isoIndices_card_eq source)).trans
        (isoLineLabelEquiv decorated).symm)) ⟨line, isolated⟩).1 :=
  Equiv.Perm.ofSubtype_apply_of_mem _ isolated

theorem canonicalPerm_closed (line : decorated.molecule.data.incidence.Line)
    (isolated : IsIsolatedTopRootLine decorated line) :
    IsIsolatedTopRootLine decorated (canonicalPerm source line) := by
  rw [canonicalPerm_of_isolated source isolated]
  exact (((isoLineIndexEquiv source).trans
    ((canonicalBijection (isoIndices source) (isoLabels decorated) (isoIndices_card_eq source)).trans
      (isoLineLabelEquiv decorated).symm)) ⟨line, isolated⟩).2

/-- The label carried by an isolated line after the canonical permutation. -/
theorem canonicalPerm_label {line : decorated.molecule.data.incidence.Line}
    (isolated : IsIsolatedTopRootLine decorated line) :
    decorated.molecule.labels (canonicalPerm source line) =
      (canonicalBijection (isoIndices source) (isoLabels decorated) (isoIndices_card_eq source)
        (isoLineIndexEquiv source ⟨line, isolated⟩)).1 := by
  rw [canonicalPerm_of_isolated source isolated]
  change (isoLineLabelEquiv decorated ((isoLineLabelEquiv decorated).symm
    (canonicalBijection (isoIndices source) (isoLabels decorated) (isoIndices_card_eq source)
      (isoLineIndexEquiv source ⟨line, isolated⟩)))).1 = _
  rw [Equiv.apply_symm_apply]

/-- The canonical representative of the same gain-preserving class. -/
abbrev canonicalMolecule : InitialGainMolecule := relabelLines decorated (canonicalPerm source)

theorem canonicalMolecule_equivalent :
    InitialGainMoleculeEquivalent (canonicalMolecule source) decorated :=
  relabelLines_equivalent decorated (canonicalPerm source) (canonicalPerm_support source)
    (canonicalPerm_closed source)

theorem canonicalMolecule_rootLabelSet :
    (canonicalMolecule source).molecule.labels.rootLabelSet
        (canonicalMolecule source).molecule.data.layers =
      decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers :=
  relabelLines_rootLabelSet decorated (canonicalPerm source) (canonicalPerm_support source)
    (canonicalPerm_closed source)

/-- The reader input of the canonical representative: its data are unchanged. -/
theorem canonicalInput : TruncationInput ell (canonicalMolecule source) P :=
  ⟨⟨source.geometry.lowest, source.geometry.highest, source.geometry.lifespans⟩,
    source.emptyCross, source.occurring, source.initialForest⟩

end Molecule

/-! ## The partial label graph and the canonical complete code -/

section Canonical

variable {scales : RealScaleSequence} {ell : PositiveCumulantLayerIndex scales.layers}
variable {decorated : InitialGainMolecule} {P : ℕ}
variable (source : TruncationInput ell decorated P)

/-- The partial label graph: the non-isolated top roots, with their slots
and labels. -/
def partialGraph :
    Finset ((source.finiteLayerFamily (proposition72LastLayer ell)).realized.Line × ℕ) :=
  ((decorated.molecule.data.layers.linesCrossingAt
      (source.geometry.physicalLayer (proposition72LastLayer ell))).attach.filter
        fun line => ¬ IsIsolatedTopRootLine decorated line.1).image
    fun line => (topSlot source line, decorated.molecule.labels line.1)

/-! The actual cut code and its line decoder read only the data of the cut,
never its labels. This is checked once on a cut whose labels are free
variables, and then transported to the canonical representative. -/

/-- The actual one-layer incidence code does not read the labels. -/
private theorem incidenceCode_relabel (data : MoleculeData) (wellFormed : data.WellFormed)
    (first second : LineLabeling data.incidence ℕ) (layer : AtomLayer data.layers.bounds) :
    proposition72ActualSingleLayerIncidenceCode ⟨data, wellFormed, first⟩ layer =
      proposition72ActualSingleLayerIncidenceCode ⟨data, wellFormed, second⟩ layer :=
  rfl

/-- The line decoder into a fixed code does not read the labels. -/
private theorem presentationLines_relabel {code : Proposition72RealizedIncidenceCode}
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (first second : LineLabeling data.incidence ℕ) (layer : AtomLayer data.layers.bounds)
    (allAtoms : ∀ atom, atom ∈ data.layers.atomsAt layer)
    (firstRead : (Proposition72SingleLayerPresentation.mk ⟨data, wellFormed, first⟩ layer
      allAtoms).incidenceCode = code.1)
    (secondRead : (Proposition72SingleLayerPresentation.mk ⟨data, wellFormed, second⟩ layer
      allAtoms).incidenceCode = code.1)
    (line : data.incidence.Line) :
    Proposition72PresentationOfCode.lines (code := code)
        ⟨⟨⟨data, wellFormed, first⟩, layer, allAtoms⟩, firstRead⟩ line =
      Proposition72PresentationOfCode.lines (code := code)
        ⟨⟨⟨data, wellFormed, second⟩, layer, allAtoms⟩, secondRead⟩ line :=
  rfl

/-- Slot indices read through equal codes agree for any two labelings. -/
private theorem slotIndex_lines_relabel {firstCode secondCode : Proposition72RealizedIncidenceCode}
    (sameCode : firstCode = secondCode) (data : MoleculeData) (wellFormed : data.WellFormed)
    (first second : LineLabeling data.incidence ℕ) (layer : AtomLayer data.layers.bounds)
    (allAtoms : ∀ atom, atom ∈ data.layers.atomsAt layer)
    (firstRead : (Proposition72SingleLayerPresentation.mk ⟨data, wellFormed, first⟩ layer
      allAtoms).incidenceCode = firstCode.1)
    (secondRead : (Proposition72SingleLayerPresentation.mk ⟨data, wellFormed, second⟩ layer
      allAtoms).incidenceCode = secondCode.1)
    (line : data.incidence.Line) :
    slotIndex (Proposition72PresentationOfCode.lines (code := firstCode)
        ⟨⟨⟨data, wellFormed, first⟩, layer, allAtoms⟩, firstRead⟩ line) =
      slotIndex (Proposition72PresentationOfCode.lines (code := secondCode)
        ⟨⟨⟨data, wellFormed, second⟩, layer, allAtoms⟩, secondRead⟩ line) := by
  subst sameCode
  exact congrArg slotIndex (presentationLines_relabel data wellFormed first second layer
    allAtoms firstRead secondRead line)

/-- Relabeling lines leaves the top layer code unchanged. -/
private theorem topCode_relabel (D : InitialGainMolecule)
    (σ : Equiv.Perm D.molecule.data.incidence.Line)
    (relabeled : TruncationInput ell (relabelLines D σ) P) (original : TruncationInput ell D P) :
    (relabeled.finiteLayerFamily (proposition72LastLayer ell)).realized =
      (original.finiteLayerFamily (proposition72LastLayer ell)).realized := by
  apply Subtype.ext
  rw [relabeled.finiteLayerFamily_readback, original.finiteLayerFamily_readback]
  exact incidenceCode_relabel _ _ _ _ _

/-- Relabeling lines leaves every slot index unchanged. -/
private theorem slotOf_relabel (D : InitialGainMolecule)
    (σ : Equiv.Perm D.molecule.data.incidence.Line)
    (relabeled : TruncationInput ell (relabelLines D σ) P) (original : TruncationInput ell D P) :
    slotOf relabeled = slotOf original := by
  funext line
  by_cases member : line ∈ D.molecule.data.layers.linesCrossingAt
      (original.geometry.physicalLayer (proposition72LastLayer ell))
  · rw [slotOf_of_mem relabeled line member, slotOf_of_mem original line member]
    exact slotIndex_lines_relabel (topCode_relabel D σ relabeled original) _ _ _ _ _ _ _ _ _
  · have member' : line ∉ (relabelLines D σ).molecule.data.layers.linesCrossingAt
        (relabeled.geometry.physicalLayer (proposition72LastLayer ell)) := member
    unfold slotOf
    rw [dite_eq_right member', dite_eq_right member]

/-- Slot indices read only the molecule data, never the labels: the
canonical representative has the same ones. -/
theorem slotOf_canonical : slotOf (canonicalInput source) = slotOf source :=
  slotOf_relabel decorated (canonicalPerm source) (canonicalInput source) source

private theorem image_sdiff_filter_not {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {f : α → β} (injective : Set.InjOn f s) (p : α → Prop) [DecidablePred p] :
    s.image f \ (s.filter fun a => ¬ p a).image f = (s.filter p).image f := by
  ext b
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, member, rfl⟩, outside⟩
    refine ⟨a, ⟨member, ?_⟩, rfl⟩
    by_contra notP
    exact outside ⟨a, ⟨member, notP⟩, rfl⟩
  · rintro ⟨a, ⟨member, holds⟩, rfl⟩
    refine ⟨⟨a, member, rfl⟩, ?_⟩
    rintro ⟨a', ⟨member', notP⟩, same⟩
    exact notP ((injective (Finset.mem_coe.mpr member') (Finset.mem_coe.mpr member) same) ▸ holds)

/-- The root-label set is the label image of the top crossings. -/
theorem rootLabelSet_eq_topCrossing {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    H = (decorated.molecule.data.layers.linesCrossingAt
      (source.geometry.physicalLayer (proposition72LastLayer ell))).attach.image
        fun line => decorated.molecule.labels line.1 := by
  rw [← rootSet]
  ext label
  simp only [LineLabeling.rootLabelSet, Finset.mem_image, LayerData.mem_rootLines,
    Finset.mem_attach, true_and]
  constructor
  · rintro ⟨line, root, rfl⟩
    exact ⟨⟨line, (mem_topCrossing_iff source line).mpr root⟩, rfl⟩
  · rintro ⟨line, rfl⟩
    exact ⟨line.1, (mem_topCrossing_iff source line.1).mp line.2, rfl⟩

/-- The terminal label graph through slot indices. -/
theorem rootLabelGraph_index :
    (source.finitePresentation (proposition72LastLayer ell)).rootLabelGraph.image slotPair =
      decorated.molecule.data.layers.rootLines.image
        fun line => (slotOf source line, decorated.molecule.labels line) := by
  rw [rootLabelGraph_eq source, Finset.image_image]
  ext pair
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Function.comp_apply]
  constructor
  · rintro ⟨line, rfl⟩
    refine ⟨line.1, (decorated.molecule.data.layers.mem_rootLines _).mpr
      ((mem_topCrossing_iff source line.1).mp line.2), ?_⟩
    rw [slotOf_of_mem source line.1 line.2]
    rfl
  · rintro ⟨line, member, rfl⟩
    have crossing := (mem_topCrossing_iff source line).mpr
      ((decorated.molecule.data.layers.mem_rootLines line).mp member)
    refine ⟨⟨line, crossing⟩, ?_⟩
    rw [slotOf_of_mem source line crossing]
    rfl

/-- The top root subset through slot indices. -/
theorem topRoots_index :
    (source.finitePresentation (proposition72LastLayer ell)).roots.image slotIndex =
      decorated.molecule.data.layers.rootLines.image (slotOf source) := by
  rw [topRoots_eq source, Finset.image_image]
  ext n
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Function.comp_apply]
  constructor
  · rintro ⟨line, rfl⟩
    refine ⟨line.1, (decorated.molecule.data.layers.mem_rootLines _).mpr
      ((mem_topCrossing_iff source line.1).mp line.2), ?_⟩
    rw [slotOf_of_mem source line.1 line.2]
  · rintro ⟨line, member, rfl⟩
    have crossing := (mem_topCrossing_iff source line).mpr
      ((decorated.molecule.data.layers.mem_rootLines line).mp member)
    refine ⟨⟨line, crossing⟩, ?_⟩
    rw [slotOf_of_mem source line crossing]

/-- The partial graph through slot indices. -/
theorem partialGraph_index :
    (partialGraph source).image slotPair =
      (decorated.molecule.data.layers.rootLines.filter fun line =>
        ¬ IsIsolatedTopRootLine decorated line).image
          fun line => (slotOf source line, decorated.molecule.labels line) := by
  unfold partialGraph
  rw [Finset.image_image]
  ext pair
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨line, notIsolated, rfl⟩
    refine ⟨line.1, ⟨(decorated.molecule.data.layers.mem_rootLines _).mpr
      ((mem_topCrossing_iff source line.1).mp line.2), notIsolated⟩, ?_⟩
    rw [slotOf_of_mem source line.1 line.2]
    rfl
  · rintro ⟨line, ⟨member, notIsolated⟩, rfl⟩
    have crossing := (mem_topCrossing_iff source line).mpr
      ((decorated.molecule.data.layers.mem_rootLines line).mp member)
    refine ⟨⟨line, crossing⟩, notIsolated, ?_⟩
    rw [slotOf_of_mem source line crossing]
    rfl

theorem partialGraph_fst_index :
    ((partialGraph source).image Prod.fst).image slotIndex =
      (decorated.molecule.data.layers.rootLines.filter fun line =>
        ¬ IsIsolatedTopRootLine decorated line).image (slotOf source) := by
  have mapped := congrArg (Finset.image Prod.fst) (partialGraph_index source)
  simp only [Finset.image_image] at mapped ⊢
  exact mapped

theorem partialGraph_snd :
    (partialGraph source).image Prod.snd =
      (decorated.molecule.data.layers.rootLines.filter fun line =>
        ¬ IsIsolatedTopRootLine decorated line).image decorated.molecule.labels := by
  have mapped := congrArg (Finset.image Prod.snd) (partialGraph_index source)
  simp only [Finset.image_image] at mapped
  exact mapped

/-- The canonical index pairing is the graph of the canonical permutation
on the isolated top roots. -/
theorem canonicalIndexPairing_isolated :
    canonicalIndexPairing (isoIndices source) (isoLabels decorated) =
      (isoLines decorated).image fun line =>
        (slotOf source line, decorated.molecule.labels (canonicalPerm source line)) := by
  unfold canonicalIndexPairing
  rw [dite_eq_left (isoIndices_card_eq source)]
  ext pair
  constructor
  · intro member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨⟨line, isolated⟩, named⟩ := (isoLineIndexEquiv source).surjective index
    refine Finset.mem_image.mpr ⟨line, mem_isoLines isolated, ?_⟩
    have value : slotOf source line = index.1 :=
      (isoLineIndexEquiv_apply source ⟨line, isolated⟩).symm.trans (congrArg Subtype.val named)
    rw [canonicalPerm_label source isolated, named, value]
  · intro member
    obtain ⟨line, lineMember, rfl⟩ := Finset.mem_image.mp member
    have isolated := (Finset.mem_filter.mp lineMember).2
    refine Finset.mem_image.mpr ⟨isoLineIndexEquiv source ⟨line, isolated⟩,
      Finset.mem_attach _ _, ?_⟩
    rw [canonicalPerm_label source isolated]
    rfl

/-- The complete terminal label graph of the canonical representative is
canonical: partial graph plus the canonical pairing of the isolated slots. -/
theorem canonical_rootLabelGraph {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    ((canonicalInput source).finitePresentation (proposition72LastLayer ell)).rootLabelGraph =
      partialGraph (canonicalInput source) ∪ canonicalPairing
        (((canonicalInput source).finitePresentation (proposition72LastLayer ell)).roots \
          (partialGraph (canonicalInput source)).image Prod.fst)
        (H \ (partialGraph (canonicalInput source)).image Prod.snd) := by
  have labelsEq : H = decorated.molecule.data.layers.rootLines.image decorated.molecule.labels :=
    rootSet.symm
  apply Finset.image_injective slotPair_injective
  rw [Finset.image_union, image_canonicalPairing, Finset.image_sdiff _ _ slotIndex_injective,
    rootLabelGraph_index (canonicalInput source), partialGraph_index (canonicalInput source),
    topRoots_index (canonicalInput source), partialGraph_fst_index (canonicalInput source),
    partialGraph_snd (canonicalInput source), slotOf_canonical source]
  show decorated.molecule.data.layers.rootLines.image (fun line =>
        (slotOf source line, decorated.molecule.labels (canonicalPerm source line))) =
      ((decorated.molecule.data.layers.rootLines.filter fun line =>
          ¬ IsIsolatedTopRootLine decorated line).image fun line =>
        (slotOf source line, decorated.molecule.labels (canonicalPerm source line))) ∪
      canonicalIndexPairing
        (decorated.molecule.data.layers.rootLines.image (slotOf source) \
          (decorated.molecule.data.layers.rootLines.filter fun line =>
            ¬ IsIsolatedTopRootLine decorated line).image (slotOf source))
        (H \ (decorated.molecule.data.layers.rootLines.filter fun line =>
            ¬ IsIsolatedTopRootLine decorated line).image fun line =>
              decorated.molecule.labels (canonicalPerm source line))
  have nonIsolatedLabels :
      ((decorated.molecule.data.layers.rootLines.filter fun line =>
          ¬ IsIsolatedTopRootLine decorated line).image fun line =>
            decorated.molecule.labels (canonicalPerm source line)) =
        (decorated.molecule.data.layers.rootLines.filter fun line =>
          ¬ IsIsolatedTopRootLine decorated line).image decorated.molecule.labels := by
    apply Finset.image_congr
    intro line member
    show decorated.molecule.labels (canonicalPerm source line) = decorated.molecule.labels line
    rw [canonicalPerm_of_not_isolated source (Finset.mem_filter.mp member).2]
  rw [nonIsolatedLabels, image_sdiff_filter_not (slotOf_injOn source), labelsEq,
    image_sdiff_filter_not decorated.molecule.labels.injective.injOn]
  change _ = _ ∪ canonicalIndexPairing (isoIndices source) (isoLabels decorated)
  rw [canonicalIndexPairing_isolated source]
  conv_lhs => rw [← Finset.filter_union_filter_not_eq
    (fun line => IsIsolatedTopRootLine decorated line) decorated.molecule.data.layers.rootLines]
  rw [Finset.image_union, Finset.union_comm]
  rfl

/-- The stored top empty count is `s − κ`. -/
theorem topEmpty_eq {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    (source.finiteLayerFamily (proposition72LastLayer ell)).1.2.1 =
      H.card - truncationTopKappa decorated := by
  set top := source.geometry.physicalLayer (proposition72LastLayer ell) with topDef
  have readback : (source.finiteLayerFamily (proposition72LastLayer ell)).1.2.1 =
      Fintype.card (Proposition72EmptyEdge (decorated.molecule.layerCut top)) :=
    congrArg Prod.snd (source.finiteLayerFamily_readback (proposition72LastLayer ell))
  have named : Fintype.card (Proposition72EmptyEdge (decorated.molecule.layerCut top)) =
      Fintype.card (decorated.molecule.data.LayerEmptyEdge top) :=
    (Fintype.card_congr (proposition72ActualCutEmptyEdgeEquiv decorated.molecule top)).symm
  have filterEq : (Finset.univ.filter fun line =>
      decorated.molecule.data.IsInducedEmptyLineAt top line) =
      decorated.molecule.data.layers.rootLines.filter fun line =>
        ¬ decorated.molecule.data.incidence.LineIntersectsAtomSet
          (decorated.molecule.data.layers.atomsAt decorated.molecule.data.layers.bounds.top) line := by
    ext line
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LayerData.mem_rootLines]
    constructor
    · intro empty
      refine ⟨(mem_topCrossing_iff source line).mp (source.emptyCross _ line empty), ?_⟩
      have notMeeting := empty.2
      rw [topDef, source.geometry.physicalLayer_terminal] at notMeeting
      exact notMeeting
    · rintro ⟨root, notMeeting⟩
      have crossing := (mem_topCrossing_iff source line).mpr root
      refine ⟨decorated.molecule.data.layers.linesCrossingAt_subset_linesOccurringAt _ crossing, ?_⟩
      rw [topDef, source.geometry.physicalLayer_terminal]
      exact notMeeting
  have card := Fintype.card_subtype (fun line => decorated.molecule.data.IsInducedEmptyLineAt top line)
  have split := Finset.card_filter_add_card_filter_not
    (s := decorated.molecule.data.layers.rootLines)
    (p := fun line => decorated.molecule.data.incidence.LineIntersectsAtomSet
      (decorated.molecule.data.layers.atomsAt decorated.molecule.data.layers.bounds.top) line)
  have roots := decorated.molecule.labels.card_rootLabelSet decorated.molecule.data.layers
  rw [rootSet] at roots
  change H.card = decorated.molecule.data.layers.rootLines.card at roots
  unfold truncationTopKappa
  change Fintype.card {line // decorated.molecule.data.IsInducedEmptyLineAt top line} =
    Finset.card (Finset.univ.filter fun line => decorated.molecule.data.IsInducedEmptyLineAt top line)
    at card
  rw [readback, named]
  change Fintype.card {line // decorated.molecule.data.IsInducedEmptyLineAt top line} = _
  rw [card, filterEq]
  omega

/-- Every empty top slot is a top root slot. -/
theorem emptySlots_subset_roots :
    emptySlots (source.finiteLayerFamily (proposition72LastLayer ell)).realized ⊆
      (source.finitePresentation (proposition72LastLayer ell)).roots := by
  set top := source.geometry.physicalLayer (proposition72LastLayer ell) with topDef
  intro slot member
  obtain ⟨edge', edgeMember, rfl⟩ := Finset.mem_image.mp member
  have form' := (Finset.mem_filter.mp edgeMember).2
  let presentation := source.finitePresentation (proposition72LastLayer ell)
  let edge := presentation.primitive.edgeEquiv.symm edge'
  have form : presentation.1.molecule.data.incidence.edgeForm edge = .emptyEnd := by
    rw [← presentation.primitive_form edge, Equiv.apply_symm_apply]
    exact form'
  have owner : presentation.lines (presentation.1.molecule.data.incidence.lineOfEdge edge) =
      (source.finiteLayerFamily (proposition72LastLayer ell)).realized.presentation.molecule.data.incidence.lineOfEdge
        edge' := by
    rw [presentation.lines_owner edge, Equiv.apply_symm_apply]
  let emptyLine := (proposition72ActualCutEmptyEdgeEquiv decorated.molecule top).symm ⟨edge, form⟩
  have nameEq : decorated.molecule.data.layerCutEdgeEquivIdentity top (Sum.inr emptyLine) = edge := by
    have := congrArg Subtype.val
      ((proposition72ActualCutEmptyEdgeEquiv decorated.molecule top).apply_symm_apply ⟨edge, form⟩)
    exact this
  have cutOwner : presentation.1.molecule.data.incidence.lineOfEdge edge =
      decorated.molecule.data.layerCutLineEquivIdentity top ⟨emptyLine.1, emptyLine.2.1⟩ := by
    rw [← nameEq]
    exact decorated.molecule.data.layerCutRawIncidence_lineOfEdge_naming
      decorated.molecule.wellFormed top _ (Sum.inr emptyLine)
  have crossing := source.emptyCross top emptyLine.1 emptyLine.2
  rw [← owner, cutOwner, topRoots_eq source]
  exact Finset.mem_image.mpr ⟨⟨emptyLine.1, crossing⟩, Finset.mem_attach _ _, rfl⟩

/-- The partial graph uses only literal roots and their labels. -/
theorem partialGraph_subset {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    partialGraph source ⊆ Finset.univ ×ˢ H := by
  intro pair member
  obtain ⟨line, _, rfl⟩ := Finset.mem_image.mp member
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [rootLabelSet_eq_topCrossing source rootSet]
  exact Finset.mem_image.mpr ⟨line, Finset.mem_attach _ _, rfl⟩

/-- Page 178: the non-isolated top roots are the `κ` roots meeting `M_ℓ` plus
roots charged to `s_{ℓ'}` (`ℓ' < ℓ`) or to `s₀`. -/
theorem partialGraph_card_le :
    (partialGraph source).card ≤ truncationTopKappa decorated + truncationLowerRho decorated := by
  set top := decorated.molecule.data.layers.bounds.top
  set crossing := decorated.molecule.data.layers.linesCrossingAt
    (source.geometry.physicalLayer (proposition72LastLayer ell)) with crossingDef
  let meeting := decorated.molecule.data.layers.rootLines.filter fun line =>
    decorated.molecule.data.incidence.LineIntersectsAtomSet
      (decorated.molecule.data.layers.atomsAt top) line
  let lower := (Finset.univ.erase top).biUnion fun layer =>
    decorated.molecule.data.layers.linesCrossingAt layer
  let supported := decorated.molecule.data.incidence.lineFinset.filter fun line =>
    decorated.gain.LineHasInitialSupport decorated.molecule.wellFormed line
  have attachCard : ((crossing.attach.filter fun line =>
      ¬ IsIsolatedTopRootLine decorated line.1).card) =
      (crossing.filter fun line => ¬ IsIsolatedTopRootLine decorated line).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext line
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨line, member⟩, notIsolated, rfl⟩
      exact ⟨member, notIsolated⟩
    · rintro ⟨member, notIsolated⟩
      exact ⟨⟨line, member⟩, notIsolated, rfl⟩
  have cover : (crossing.filter fun line => ¬ IsIsolatedTopRootLine decorated line) ⊆
      meeting ∪ (lower ∪ supported) := by
    intro line member
    obtain ⟨crossingMember, notIsolated⟩ := Finset.mem_filter.mp member
    have root := (mem_topCrossing_iff source line).mp crossingMember
    by_cases meets : decorated.molecule.data.incidence.LineIntersectsAtomSet
        (decorated.molecule.data.layers.atomsAt top) line
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(decorated.molecule.data.layers.mem_rootLines line).mpr root, meets⟩)
    · apply Finset.mem_union_right
      have occurs : line ∈ decorated.molecule.data.layers.linesOccurringAt top := by
        have := decorated.molecule.data.layers.linesCrossingAt_subset_linesOccurringAt _
          crossingMember
        rwa [source.geometry.physicalLayer_terminal] at this
      by_cases supportedLine : decorated.gain.LineHasInitialSupport decorated.molecule.wellFormed line
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨decorated.molecule.data.incidence.mem_lineFinset line, supportedLine⟩)
      · apply Finset.mem_union_left
        have early : (decorated.molecule.data.layers.startLayer line).1 ≠
            decorated.molecule.data.layers.bounds.ellHi := fun born =>
          notIsolated ⟨root, ⟨occurs, meets⟩, born, supportedLine⟩
        have notTop : decorated.molecule.data.layers.startLayer line ≠ top := fun same =>
          early (congrArg Subtype.val same)
        refine Finset.mem_biUnion.mpr ⟨decorated.molecule.data.layers.startLayer line,
          Finset.mem_erase.mpr ⟨notTop, Finset.mem_univ _⟩, ?_⟩
        refine (decorated.molecule.data.layers.mem_linesCrossingAt _ line).mpr ⟨le_rfl, ?_⟩
        have rootFinish : decorated.molecule.data.layers.finishLayer line = .rootSentinel := root
        rw [rootFinish]
        trivial
  have lowerCard : lower.card ≤ ∑ layer ∈ Finset.univ.erase top,
      decorated.molecule.layerCrossingNumber layer := Finset.card_biUnion_le
  have lowerBudget : (∑ layer ∈ Finset.univ.erase top, decorated.molecule.layerCrossingNumber layer) ≤
      ∑ layer ∈ Finset.univ.erase top, (decorated.molecule.layerCrossingNumber layer +
        (decorated.molecule.layerRecollisionNumber layer).toNat) :=
    Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  have supportedCard : supported.card = decorated.initialSupportParticleNumber := rfl
  calc
    (partialGraph source).card ≤ (crossing.attach.filter fun line =>
        ¬ IsIsolatedTopRootLine decorated line.1).card := Finset.card_image_le
    _ = (crossing.filter fun line => ¬ IsIsolatedTopRootLine decorated line).card := attachCard
    _ ≤ (meeting ∪ (lower ∪ supported)).card := Finset.card_le_card cover
    _ ≤ meeting.card + (lower.card + supported.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ truncationTopKappa decorated + truncationLowerRho decorated := by
      apply Nat.add_le_add_left
      calc
        lower.card + supported.card ≤
            (∑ layer ∈ Finset.univ.erase top, (decorated.molecule.layerCrossingNumber layer +
              (decorated.molecule.layerRecollisionNumber layer).toNat)) +
              decorated.initialSupportParticleNumber :=
          Nat.add_le_add (lowerCard.trans lowerBudget) supportedCard.le
        _ = truncationLowerRho decorated := Nat.add_comm _ _

/-- The lower part of the profile is `ρ'`. -/
theorem lowerProfile_sum :
    decorated.initialSupportParticleNumber +
        (∑ k ∈ Finset.univ.erase (proposition72LastLayer ell), source.extraProfile k) +
        (∑ k ∈ Finset.univ.erase (proposition72LastLayer ell), source.rootProfile k) =
      truncationLowerRho decorated := by
  have transport : ∀ f : AtomLayer decorated.molecule.data.layers.bounds → ℕ,
      (∑ k ∈ Finset.univ.erase (proposition72LastLayer ell), f (source.geometry.physicalLayer k)) =
        ∑ layer ∈ Finset.univ.erase decorated.molecule.data.layers.bounds.top, f layer := by
    intro f
    have whole : (∑ k, f (source.geometry.physicalLayer k)) = ∑ layer, f layer :=
      Fintype.sum_equiv source.geometry.physicalLayerEquiv _ _ (fun _ => rfl)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (proposition72LastLayer ell)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ decorated.molecule.data.layers.bounds.top),
      source.geometry.physicalLayer_terminal] at whole
    exact Nat.add_right_cancel whole
  have extra := transport fun layer => (decorated.molecule.layerRecollisionNumber layer).toNat
  have roots := transport fun layer => decorated.molecule.layerCrossingNumber layer
  unfold truncationLowerRho
  rw [Finset.sum_add_distrib]
  unfold TruncationInput.extraProfile TruncationInput.rootProfile
  rw [extra, roots]
  ring

/-- The top crossing coordinate is the literal root count. -/
theorem topRootProfile {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    source.rootProfile (proposition72LastLayer ell) = H.card := by
  have roots := decorated.molecule.labels.card_rootLabelSet decorated.molecule.data.layers
  rw [rootSet] at roots
  unfold TruncationInput.rootProfile LabeledMolecule.layerCrossingNumber
  rw [source.geometry.physicalLayer_terminal,
    decorated.molecule.data.layers.linesCrossingAt_top_eq_rootLines]
  exact roots.symm

/-- The top rank coordinate is the literal top rank. -/
theorem topExtraProfile :
    source.extraProfile (proposition72LastLayer ell) =
      (decorated.molecule.layerRecollisionNumber decorated.molecule.data.layers.bounds.top).toNat := by
  unfold TruncationInput.extraProfile
  rw [source.geometry.physicalLayer_terminal]

/-- The profile of a source. -/
def kappaProfileOf {m rhoPrime cap : ℕ} {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H)
    (atoms : decorated.molecule.data.incidence.atomCount = m)
    (lower : truncationLowerRho decorated = rhoPrime)
    (topRank : (decorated.molecule.layerRecollisionNumber
      decorated.molecule.data.layers.bounds.top).toNat ≤ cap) :
    KappaProfile ell m rhoPrime H.card cap :=
  ⟨(source.atomProfile, source.extraProfile, source.rootProfile,
      decorated.initialSupportParticleNumber),
    source.atomProfile_sum.trans atoms, (lowerProfile_sum source).trans lower,
    topRootProfile source rootSet, (topExtraProfile source).trans_le topRank⟩

section CanonicalCode

/- Every comparison of code families below goes through the projections of the
packed code and never needs the bounded layer codes themselves. Keeping the
layer-code family sealed here (an elaboration hint only; the definition is
unchanged) makes the elaborator reduce those projections instead of expanding
the layer codes. -/
attribute [local irreducible] TruncationInput.finiteLayerFamily

/-- The complete packed code of the canonical representative. -/
def canonicalFullCode {m rhoPrime cap : ℕ} {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H)
    (atoms : decorated.molecule.data.incidence.atomCount = m)
    (lower : truncationLowerRho decorated = rhoPrime)
    (topRank : (decorated.molecule.layerRecollisionNumber
      decorated.molecule.data.layers.bounds.top).toNat ≤ cap) :
    KappaFullCode ell m rhoPrime H.card cap P H :=
  ⟨kappaProfileOf (canonicalInput source)
      ((canonicalMolecule_rootLabelSet source).trans rootSet) atoms lower topRank,
    TruncationInput.actualPackedCode (canonicalInput source)
      ((canonicalMolecule_rootLabelSet source).trans rootSet)⟩

theorem canonicalFullCode_canonical {m rhoPrime cap : ℕ} {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H)
    (atoms : decorated.molecule.data.incidence.atomCount = m)
    (lower : truncationLowerRho decorated = rhoPrime)
    (topRank : (decorated.molecule.layerRecollisionNumber
      decorated.molecule.data.layers.bounds.top).toNat ≤ cap) :
    IsCanonicalLabels (canonicalFullCode source rootSet atoms lower topRank)
      (partialGraph (canonicalInput source)) :=
  canonical_rootLabelGraph source rootSet

/-- The reduced reader of a source: the reduced code of its canonical
representative. -/
def kappaReader {m rhoPrime kappa cap : ℕ} {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H)
    (atoms : decorated.molecule.data.incidence.atomCount = m)
    (lower : truncationLowerRho decorated = rhoPrime)
    (kappaEq : truncationTopKappa decorated = kappa)
    (topRank : (decorated.molecule.layerRecollisionNumber
      decorated.molecule.data.layers.bounds.top).toNat ≤ cap) :
    KappaCountCarrier ell m rhoPrime kappa cap P H :=
  reduceCode (canonicalFullCode source rootSet atoms lower topRank)
    (partialGraph (canonicalInput source))
    ((topEmpty_eq (canonicalInput source)
      ((canonicalMolecule_rootLabelSet source).trans rootSet)).trans (by rw [← kappaEq]; rfl))
    (emptySlots_subset_roots (canonicalInput source))
    (partialGraph_subset (canonicalInput source)
      ((canonicalMolecule_rootLabelSet source).trans rootSet))
    ((partialGraph_card_le (canonicalInput source)).trans (by rw [← kappaEq, ← lower]; rfl))

end CanonicalCode

end Canonical

/-! ## Injectivity of the reduced reader -/

section Injectivity

variable {scales : RealScaleSequence} {ell : PositiveCumulantLayerIndex scales.layers}
variable {P : ℕ}

/- As for the canonical code: code families are compared through projections
only (elaboration hint; the definition is unchanged). -/
attribute [local irreducible] TruncationInput.finiteLayerFamily

/-- Equal reduced codes come from gain-preserving equivalent molecules. -/
theorem kappaReader_equivalent {M N : InitialGainMolecule}
    (sourceM : TruncationInput ell M P) (sourceN : TruncationInput ell N P)
    {m rhoPrime kappa cap : ℕ} {H : Finset ℕ}
    (rootSetM : M.molecule.labels.rootLabelSet M.molecule.data.layers = H)
    (rootSetN : N.molecule.labels.rootLabelSet N.molecule.data.layers = H)
    (atomsM : M.molecule.data.incidence.atomCount = m)
    (atomsN : N.molecule.data.incidence.atomCount = m)
    (lowerM : truncationLowerRho M = rhoPrime) (lowerN : truncationLowerRho N = rhoPrime)
    (kappaM : truncationTopKappa M = kappa) (kappaN : truncationTopKappa N = kappa)
    (rankM : (M.molecule.layerRecollisionNumber M.molecule.data.layers.bounds.top).toNat ≤ cap)
    (rankN : (N.molecule.layerRecollisionNumber N.molecule.data.layers.bounds.top).toNat ≤ cap)
    (same : kappaReader sourceM rootSetM atomsM lowerM kappaM rankM =
      kappaReader sourceN rootSetN atomsN lowerN kappaN rankN) :
    InitialGainMoleculeEquivalent M N := by
  have codes := eq_of_reduceCode_eq _ _ _ _ _ _ _ _ _ _ _ _ same
    (canonicalFullCode_canonical sourceM rootSetM atomsM lowerM rankM)
    (canonicalFullCode_canonical sourceN rootSetN atomsN lowerN rankN)
  have realM := TruncationInput.actualPackedRealization (canonicalInput sourceM)
    ((canonicalMolecule_rootLabelSet sourceM).trans rootSetM)
  have realN := TruncationInput.actualPackedRealization (canonicalInput sourceN)
    ((canonicalMolecule_rootLabelSet sourceN).trans rootSetN)
  have realN' : PackedRealization (canonicalFullCode sourceM rootSetM atomsM lowerM rankM).2
      (canonicalInput sourceN).geometry := by
    rw [codes]
    exact realN
  have iso := initialGainIso realM realN'
  obtain ⟨isoM⟩ := canonicalMolecule_equivalent sourceM
  obtain ⟨isoN⟩ := canonicalMolecule_equivalent sourceN
  exact ⟨(isoM.symm.trans iso).trans isoN⟩

end Injectivity

end
end Boltzmann.Estimates.Section15QuantitativeCount
