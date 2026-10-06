module

public import Boltzmann.Molecule.Layering
public import Mathlib.Data.Sym.Sym2

/-!
# Initial links of molecule particle lines

This file implements paper Definition 3.1(3). Each raw initial-link identity
owns an unordered pair of bottom ends. The symmetric-square representation
retains diagonal pairs because the base definition does not require the two
ends to be distinct. The well-formedness certificate makes the endpoint map
injective, so the identities faithfully present the paper's finite collection
as an extensional set of pairs. Different pairs may still share an endpoint:
no matching or forest condition is imposed here.

The condition that both endpoints start at physical layer `1`, and the
condition `ellLo = 1` when a link exists, are kept in a separate
well-formedness certificate. Empty ends remain valid endpoints because they
are members of `RawIncidence.BottomEnd` by convention.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

/-- The line-end bijection from Definition 3.6, lifted to unordered pairs.

The forward direction sends a pair of bottom ends to the corresponding pair
of particle lines. Its inverse takes the unique bottom end of each line.
-/
def LineEndWellFormed.bottomEndPairEquivLinePair {M : RawIncidence}
    (ends : M.LineEndWellFormed) :
    Sym2 M.BottomEnd ≃ Sym2 M.Line where
  toFun := Sym2.map ends.lineEquivBottomEnd.symm
  invFun := Sym2.map ends.lineEquivBottomEnd
  left_inv pair := by
    induction pair using Sym2.inductionOn
    simp
  right_inv pair := by
    induction pair using Sym2.inductionOn
    simp

@[simp] theorem LineEndWellFormed.bottomEndPairEquivLinePair_apply_mk
    {M : RawIncidence} (ends : M.LineEndWellFormed)
    (first second : M.BottomEnd) :
    ends.bottomEndPairEquivLinePair (Sym2.mk first second) =
      Sym2.mk (M.lineOfEdge first.1) (M.lineOfEdge second.1) := by
  rfl

@[simp] theorem LineEndWellFormed.bottomEndPairEquivLinePair_symm_apply_mk
    {M : RawIncidence} (ends : M.LineEndWellFormed)
    (first second : M.Line) :
    ends.bottomEndPairEquivLinePair.symm (Sym2.mk first second) =
      Sym2.mk (ends.bottomEndOf first) (ends.bottomEndOf second) := by
  rfl

end RawIncidence

/-- Endpoint data for all raw initial-link identities.

`Sym2` makes endpoint exchange definitional at the representation boundary.
It permits a diagonal pair. Injectivity is deliberately kept out of this raw
carrier and imposed by `InitialLinkData.WellFormed`.
-/
structure InitialLinkData (M : RawIncidence) where
  linkEnds : M.Link → Sym2 M.BottomEnd

namespace InitialLinkData

/-- Build unordered link data from two endpoint maps. Swapping the maps does
not change the resulting data. No endpoint-distinctness condition is needed.
-/
def ofEndpointMaps {M : RawIncidence}
    (first second : M.Link → M.BottomEnd) : InitialLinkData M where
  linkEnds link := Sym2.mk (first link) (second link)

@[simp] theorem linkEnds_ofEndpointMaps {M : RawIncidence}
    (first second : M.Link → M.BottomEnd) (link : M.Link) :
    (ofEndpointMaps first second).linkEnds link =
      Sym2.mk (first link) (second link) := by
  rfl

theorem ofEndpointMaps_swap {M : RawIncidence}
    (first second : M.Link → M.BottomEnd) :
    ofEndpointMaps first second = ofEndpointMaps second first := by
  have hEnds :
      (fun link => Sym2.mk (first link) (second link)) =
        fun link => Sym2.mk (second link) (first link) := by
    funext link
    exact Sym2.eq_swap
  exact congrArg InitialLinkData.mk hEnds

/-- The extensional finite set of unordered endpoint pairs represented by the
raw link identities. A well-formed endpoint map has the same cardinality as
the identity carrier. -/
def linkPairFinset {M : RawIncidence} (links : InitialLinkData M) :
    Finset (Sym2 M.BottomEnd) :=
  M.linkFinset.image links.linkEnds

@[simp] theorem mem_linkPairFinset {M : RawIncidence}
    (links : InitialLinkData M) (pair : Sym2 M.BottomEnd) :
    pair ∈ links.linkPairFinset ↔
      ∃ link : M.Link, links.linkEnds link = pair := by
  simp [linkPairFinset]

/-- A bottom end is incident to a specified initial-link identity. -/
def EndIncident {M : RawIncidence} (links : InitialLinkData M)
    (link : M.Link) (endEdge : M.BottomEnd) : Prop :=
  endEdge ∈ links.linkEnds link

instance instDecidableEndIncident {M : RawIncidence}
    (links : InitialLinkData M) (link : M.Link) (endEdge : M.BottomEnd) :
    Decidable (links.EndIncident link endEdge) := by
  unfold EndIncident
  infer_instance

/-- The unordered pair of particle lines corresponding to an initial link.

This is derived through Definition 3.6's bottom-end/line bijection rather
than stored a second time.
-/
def linkLines {M : RawIncidence} (links : InitialLinkData M)
    (ends : M.LineEndWellFormed) (link : M.Link) : Sym2 M.Line :=
  ends.bottomEndPairEquivLinePair (links.linkEnds link)

/-- A particle line is incident to a specified initial-link identity. -/
def LineIncident {M : RawIncidence} (links : InitialLinkData M)
    (ends : M.LineEndWellFormed) (link : M.Link) (line : M.Line) : Prop :=
  line ∈ links.linkLines ends link

instance instDecidableLineIncident {M : RawIncidence}
    (links : InitialLinkData M) (ends : M.LineEndWellFormed)
    (link : M.Link) (line : M.Line) :
    Decidable (links.LineIncident ends link line) := by
  unfold LineIncident
  infer_instance

@[simp] theorem lineIncident_iff_exists_end {M : RawIncidence}
    (links : InitialLinkData M) (ends : M.LineEndWellFormed)
    (link : M.Link) (line : M.Line) :
    links.LineIncident ends link line ↔
      ∃ endEdge : M.BottomEnd,
        links.EndIncident link endEdge ∧ M.lineOfEdge endEdge.1 = line := by
  change line ∈ Sym2.map ends.lineEquivBottomEnd.symm
      (links.linkEnds link) ↔ _
  rw [Sym2.mem_map]
  rfl

/-- The link identities incident to one bottom end. For well-formed data these
are in bijection with the corresponding members of `linkPairFinset`. -/
def linksAtEnd {M : RawIncidence} (links : InitialLinkData M)
    (endEdge : M.BottomEnd) : Finset M.Link :=
  M.linkFinset.filter fun link => links.EndIncident link endEdge

/-- The link identities incident to one particle line. -/
def linksAtLine {M : RawIncidence} (links : InitialLinkData M)
    (ends : M.LineEndWellFormed) (line : M.Line) : Finset M.Link :=
  M.linkFinset.filter fun link => links.LineIncident ends link line

@[simp] theorem mem_linksAtEnd {M : RawIncidence}
    (links : InitialLinkData M) (endEdge : M.BottomEnd) (link : M.Link) :
    link ∈ links.linksAtEnd endEdge ↔ links.EndIncident link endEdge := by
  simp [linksAtEnd]

@[simp] theorem mem_linksAtLine {M : RawIncidence}
    (links : InitialLinkData M) (ends : M.LineEndWellFormed)
    (line : M.Line) (link : M.Link) :
    link ∈ links.linksAtLine ends line ↔
      links.LineIncident ends link line := by
  simp [linksAtLine]

/-- A linked bottom end has physical start-layer index `1`. -/
def BottomEndStartsAtOne {M : RawIncidence} (layers : LayerData M)
    (endEdge : M.BottomEnd) : Prop :=
  (layers.startLayerOfBottomEnd endEdge).1 = 1

instance instDecidableBottomEndStartsAtOne {M : RawIncidence}
    (layers : LayerData M) (endEdge : M.BottomEnd) :
    Decidable (BottomEndStartsAtOne layers endEdge) := by
  unfold BottomEndStartsAtOne
  infer_instance

/-- Both members of one unordered endpoint pair start at physical layer `1`.
This formulation is symmetric and also handles a diagonal pair. -/
def LinkStartsAtOne {M : RawIncidence} (links : InitialLinkData M)
    (layers : LayerData M) (link : M.Link) : Prop :=
  ∀ endEdge : M.BottomEnd,
    links.EndIncident link endEdge →
      BottomEndStartsAtOne layers endEdge

/-- The initial-link conditions in paper Definition 3.1(3).

The `ellLo_eq_one` field is indexed by a link identity, hence is vacuous
exactly when there are no links. It expresses the paper's phrase "provided
ellLo = 1" without requiring `ellLo = 1` for molecules whose link carrier is
empty.
-/
structure WellFormed {M : RawIncidence} (links : InitialLinkData M)
    (layers : LayerData M) : Prop where
  linkEnds_injective : Function.Injective links.linkEnds
  ellLo_eq_one : ∀ _link : M.Link, layers.bounds.ellLo = 1
  endpoints_start_at_one : ∀ link : M.Link,
    links.LinkStartsAtOne layers link

/-- A well-formed link identity presentation has exactly the cardinality of
its extensional finite set of unordered endpoint pairs. -/
theorem WellFormed.card_linkPairFinset {M : RawIncidence}
    {links : InitialLinkData M} {layers : LayerData M}
    (h : links.WellFormed layers) :
    links.linkPairFinset.card = M.linkCount := by
  rw [linkPairFinset,
    Finset.card_image_of_injective M.linkFinset h.linkEnds_injective]
  exact M.card_linkFinset

theorem WellFormed.startLayer_eq_one_of_endIncident {M : RawIncidence}
    {links : InitialLinkData M} {layers : LayerData M}
    (h : links.WellFormed layers) {link : M.Link} {endEdge : M.BottomEnd}
    (hend : links.EndIncident link endEdge) :
    (layers.startLayerOfBottomEnd endEdge).1 = 1 := by
  exact h.endpoints_start_at_one link endEdge hend

theorem WellFormed.startLayer_eq_one_of_lineIncident {M : RawIncidence}
    {links : InitialLinkData M} {layers : LayerData M}
    (h : links.WellFormed layers) (ends : M.LineEndWellFormed)
    {link : M.Link} {line : M.Line}
    (hline : links.LineIncident ends link line) :
    (layers.startLayer line).1 = 1 := by
  rcases (links.lineIncident_iff_exists_end ends link line).mp hline with
    ⟨endEdge, hend, howner⟩
  have hstart := h.startLayer_eq_one_of_endIncident hend
  simpa [LayerData.startLayerOfBottomEnd, howner] using hstart

/-- If the lowest physical layer is not `1`, a well-formed molecule has no
initial-link identities. -/
theorem WellFormed.linkFinset_eq_empty_of_ellLo_ne_one
    {M : RawIncidence} {links : InitialLinkData M} {layers : LayerData M}
    (h : links.WellFormed layers) (hLo : layers.bounds.ellLo ≠ 1) :
    M.linkFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro link _
  exact hLo (h.ellLo_eq_one link)

/-- Cardinal form of the absence result above. -/
theorem WellFormed.linkCount_eq_zero_of_ellLo_ne_one
    {M : RawIncidence} {links : InitialLinkData M} {layers : LayerData M}
    (h : links.WellFormed layers) (hLo : layers.bounds.ellLo ≠ 1) :
    M.linkCount = 0 := by
  rw [← M.card_linkFinset, h.linkFinset_eq_empty_of_ellLo_ne_one hLo]
  rfl

end InitialLinkData

end Boltzmann.Molecule
