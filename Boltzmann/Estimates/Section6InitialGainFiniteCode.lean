module

public import Boltzmann.HardSphere.Proposition72FiniteCodeCarrier
public import Boltzmann.HardSphere.Equation571InitialGainForest

/-!
# Initial gains in the original finite code budget

Only this finite encoding uses diagonal markers. Physical initial links
remain the original non-diagonal pairs, and no marker enters a molecule,
forest, link product, or geometric integral. Filtering the stored pairs
recovers the links and the gain coordinates separately.

The combined slot has size at most the physical initial support size.
It therefore inhabits the existing initial-link choice carrier used by
the actual whole-molecule injection. The numerical carrier is unchanged;
there is no additional gain-cardinality index.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainFiniteCode

open Classical Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Combinatorics
noncomputable section

/-- The two actual initial decorations before packing into the existing
finite slot. The size budget is the full initial support, including gains. -/
structure InitialData (code : Proposition72RealizedIncidenceCode) (s0 : ℕ) where
  links : Finset (Sym2 code.Line)
  gain : Finset code.Line
  noDiag : ∀ pair ∈ links, ¬ pair.IsDiag
  size : links.card + gain.card ≤ s0

variable {code : Proposition72RealizedIncidenceCode} {s0 : ℕ}

/-- Read ordinary pairs from an internal numerical slot. -/
def decodeLinks (stored : Finset (Sym2 code.Line)) : Finset (Sym2 code.Line) :=
  stored.filter (fun pair => ¬ pair.IsDiag)

/-- Read the separately selected gain coordinates from internal markers. -/
def decodeGain (stored : Finset (Sym2 code.Line)) : Finset code.Line :=
  Finset.univ.filter (fun line => Sym2.diag line ∈ stored)

private theorem links_disjoint_markers (input : InitialData code s0) :
    Disjoint input.links (input.gain.image Sym2.diag) := by
  apply Finset.disjoint_left.mpr
  intro pair linked marked
  obtain ⟨line, _, rfl⟩ := Finset.mem_image.mp marked
  exact input.noDiag _ linked (Sym2.diag_isDiag line)

/-- Pure finite code: ordinary links and diagonal gain markers share the
old bounded unordered-pair slot. -/
def initialCode (input : InitialData code s0) :
    Proposition72CanonicalInitialLinkChoices code s0 :=
  ⟨input.links ∪ input.gain.image Sym2.diag, by
    rw [Finset.card_union_of_disjoint (links_disjoint_markers input),
      Finset.card_image_of_injective _ Sym2.diag_injective]
    exact input.size⟩

/-- The off-diagonal filter reads back all and only the physical links. -/
theorem initialCode_links (input : InitialData code s0) :
    decodeLinks (initialCode input).1 = input.links := by
  ext pair
  constructor
  · intro member
    obtain ⟨member, offDiagonal⟩ := Finset.mem_filter.mp member
    rcases Finset.mem_union.mp member with linked | marked
    · exact linked
    · obtain ⟨line, _, rfl⟩ := Finset.mem_image.mp marked
      exact False.elim (offDiagonal (Sym2.diag_isDiag line))
  · intro linked
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ linked, input.noDiag pair linked⟩

/-- Membership of a diagonal marker reads exactly its selected gain line. -/
private theorem initialCode_diag_mem (input : InitialData code s0) (line : code.Line) :
    Sym2.diag line ∈ (initialCode input).1 ↔ line ∈ input.gain := by
  constructor
  · intro member
    rcases Finset.mem_union.mp member with linked | marked
    · exact False.elim (input.noDiag _ linked (Sym2.diag_isDiag line))
    · obtain ⟨other, selected, same⟩ := Finset.mem_image.mp marked
      exact (Sym2.diag_injective same) ▸ selected
  · intro selected
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨line, selected, rfl⟩)

/-- The diagonal filter recovers the complete gain set without a new
identity or an extra coordinate for its cardinality. -/
theorem initialCode_gain (input : InitialData code s0) :
    decodeGain (initialCode input).1 = input.gain := by
  ext line
  simp only [decodeGain, Finset.mem_filter, Finset.mem_univ, true_and,
    initialCode_diag_mem]

/-- Actual original links have distinct endpoints, from their actual
bottom forest. This is a producer, not a new non-diagonality premise. -/
private theorem originalLink_not_isDiag (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (link : M.data.incidence.Link) :
    ¬ (M.data.links.linkLines M.wellFormed.lineEndWellFormed link).IsDiag := by
  let canonical : Equation571InitialGainForest (initialLinkLabelSet M) :=
    ⟨equation571CanonicalInitialLinkPairs M,
      equation571CanonicalInitialLinkPairs_isForest M lowest forest⟩
  have offDiagonal := canonical.edge_not_isDiag
    (equation571RawLinkEquivCanonicalInitialPair M link)
  have injective : Function.Injective
      (fun vertex : Equation571InitialVertex (initialLinkLabelSet M) =>
        (equation571InitialSupportBottomLineEmbedding M lowest vertex).1) :=
    Subtype.val_injective.comp
      (equation571InitialSupportBottomLineEmbedding M lowest).injective
  rw [equation571CanonicalInitialLinkPair_map_line M lowest link]
  exact fun diagonal => offDiagonal ((Sym2.isDiag_map injective).mp diagonal)

/-- The same endpoint fact in any fixed canonical presentation fiber. -/
theorem presentationLinks_not_isDiag
    (presentation : Proposition72PresentationOfCode code)
    (lowest : presentation.1.molecule.data.layers.bounds.ellLo = 1)
    (forest : presentation.1.molecule.data.BottomInitialLinkGraphIsForest
      presentation.1.molecule.wellFormed)
    (pair : Sym2 code.Line) (member : pair ∈ presentation.links) :
    ¬ pair.IsDiag := by
  obtain ⟨link, _, rfl⟩ := Finset.mem_image.mp member
  change ¬ (Sym2.map presentation.lines
    (presentation.1.molecule.data.links.linkLines
      presentation.1.molecule.wellFormed.lineEndWellFormed link)).IsDiag
  exact fun diagonal => originalLink_not_isDiag presentation.1.molecule lowest forest link
    ((Sym2.isDiag_map presentation.lines.injective).mp diagonal)

/-- All other complete-code coordinates are literally the old ones.
Only the presentation of the single initial slot is split into two sets. -/
abbrev FullCodeInput (Index Interface : Type*) (m R s : Index → ℕ) (P : ℕ)
    (lower upper : Interface → Index) (first last : Index) (s0 : ℕ) (H : Finset ℕ) :=
  Σ codes : Proposition72LayerCodeFamily Index m R s P,
    (∀ layer, Proposition72RootSubsetChoices (codes layer).realized (s layer)) ×
    (∀ boundary, Proposition72MatchingGraphChoices
      (codes (lower boundary)).realized.Line (codes (upper boundary)).realized.Line
      (s (lower boundary))) ×
    InitialData (codes first).realized s0 ×
    Proposition72RootLabelGraphChoices (codes last).realized H (s last)

section CompleteCode
variable {Index Interface : Type*} {m R s : Index → ℕ} {P : ℕ}
variable {lower upper : Interface → Index} {first last : Index} {H : Finset ℕ}

/-- The corrected decoration uses the same original complete code carrier. -/
def fullCode (input : FullCodeInput Index Interface m R s P lower upper first last s0 H) :
    Proposition72FullCodeChoices Index Interface m R s P lower upper first last s0 H :=
  ⟨input.1, input.2.1, input.2.2.1, initialCode input.2.2.2.1, input.2.2.2.2⟩

end CompleteCode

end
end Boltzmann.Estimates.Section6InitialGainFiniteCode
