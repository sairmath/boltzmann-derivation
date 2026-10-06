module

public import Boltzmann.Molecule.ODeletionAtSiteExistence

/-!
# Canonical raw-incidence construction for one O-deletion site

This candidate production module exposes only the auditable raw-surgery result
and its constructor from splice admissibility.  Canonical representatives,
finite namings, and proof helpers remain implementation-private.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-- Representatives for the two-pair edge quotient.  The lower edge on each
strand names the replacement; the two upper identities are omitted. -/
private abbrev CanonicalODeletionEdgeRepresentative
    {M : RawIncidence} (site : ODeletionSite M) :=
  {edge : M.Edge //
    edge ≠ site.first.upper ∧ edge ≠ site.second.upper}

/-- Canonical representative of a source edge in the two-pair quotient. -/
private def canonicalODeletionEdgeRepresentative
    {M : RawIncidence} (site : ODeletionSite M) (edge : M.Edge) :
    CanonicalODeletionEdgeRepresentative site :=
  if hFirst : edge ∈ site.first.edges then
    ⟨site.first.lower, site.first_lower_ne_first_upper,
      site.first_lower_ne_second_upper⟩
  else if hSecond : edge ∈ site.second.edges then
    ⟨site.second.lower, site.first_upper_ne_second_lower.symm,
      site.second_lower_ne_second_upper⟩
  else
    ⟨edge,
      fun h => hFirst (by simp [OStrandAt.edges, h]),
      fun h => hSecond (by simp [OStrandAt.edges, h])⟩

namespace canonicalODeletionEdgeRepresentative

variable {M : RawIncidence} (site : ODeletionSite M)

@[simp] private theorem first_lower :
    canonicalODeletionEdgeRepresentative site site.first.lower =
      ⟨site.first.lower, site.first_lower_ne_first_upper,
        site.first_lower_ne_second_upper⟩ := by
  rw [canonicalODeletionEdgeRepresentative, dite_eq_left site.first.lower_mem_edges]

@[simp] private theorem first_upper :
    (canonicalODeletionEdgeRepresentative site site.first.upper).1 =
      site.first.lower := by
  rw [canonicalODeletionEdgeRepresentative, dite_eq_left site.first.upper_mem_edges]

@[simp] private theorem second_lower :
    (canonicalODeletionEdgeRepresentative site site.second.lower).1 =
      site.second.lower := by
  have hnotFirst : site.second.lower ∉ site.first.edges := fun h =>
    (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
      h site.second.lower_mem_edges
  rw [canonicalODeletionEdgeRepresentative, dite_eq_right hnotFirst,
    dite_eq_left site.second.lower_mem_edges]

@[simp] private theorem second_upper :
    (canonicalODeletionEdgeRepresentative site site.second.upper).1 =
      site.second.lower := by
  have hnotFirst : site.second.upper ∉ site.first.edges := fun h =>
    (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
      h site.second.upper_mem_edges
  rw [canonicalODeletionEdgeRepresentative, dite_eq_right hnotFirst,
    dite_eq_left site.second.upper_mem_edges]

@[simp] private theorem of_not_upper (edge : M.Edge)
    (hFirst : edge ≠ site.first.upper)
    (hSecond : edge ≠ site.second.upper) :
    canonicalODeletionEdgeRepresentative site edge = ⟨edge, hFirst, hSecond⟩ := by
  by_cases hFirstLower : edge = site.first.lower
  · subst edge
    rw [first_lower]
  by_cases hSecondLower : edge = site.second.lower
  · subst edge
    apply Subtype.ext
    exact second_lower site
  have hnotFirst : edge ∉ site.first.edges := by
    simp [OStrandAt.edges, hFirstLower, hFirst]
  have hnotSecond : edge ∉ site.second.edges := by
    simp [OStrandAt.edges, hSecondLower, hSecond]
  rw [canonicalODeletionEdgeRepresentative, dite_eq_right hnotFirst,
    dite_eq_right hnotSecond]

private theorem surjective : Function.Surjective
    (canonicalODeletionEdgeRepresentative site) := by
  intro representative
  refine ⟨representative.1, ?_⟩
  exact of_not_upper site representative.1
    representative.2.1 representative.2.2

private theorem eq_iff (first second : M.Edge) :
    canonicalODeletionEdgeRepresentative site first =
        canonicalODeletionEdgeRepresentative site second ↔
      first = second ∨
        (first ∈ site.first.edges ∧ second ∈ site.first.edges) ∨
        (first ∈ site.second.edges ∧ second ∈ site.second.edges) := by
  by_cases hFirstA : first ∈ site.first.edges
  · by_cases hSecondA : second ∈ site.first.edges
    · simp [canonicalODeletionEdgeRepresentative, hFirstA, hSecondA]
    · have hFirstNotB : first ∉ site.second.edges := fun h =>
        (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges) hFirstA h
      by_cases hSecondB : second ∈ site.second.edges
      · have hne : site.first.lower ≠ site.second.lower :=
          site.first_lower_ne_second_lower
        have hFirstNeSecond : first ≠ second := by
          intro h
          subst second
          exact hSecondA hFirstA
        simp [canonicalODeletionEdgeRepresentative, hFirstA, hSecondA,
          hSecondB, hFirstNotB, hne, hFirstNeSecond]
      · have hne : site.first.lower ≠ second := by
          intro h
          subst second
          exact hSecondA site.first.lower_mem_edges
        have hFirstNeSecond : first ≠ second := by
          intro h
          subst second
          exact hSecondA hFirstA
        simp [canonicalODeletionEdgeRepresentative, hFirstA, hSecondA,
          hSecondB, hFirstNotB, hne, hFirstNeSecond]
  · by_cases hFirstB : first ∈ site.second.edges
    · have hFirstNotA := hFirstA
      by_cases hSecondA : second ∈ site.first.edges
      · have hSecondNotB : second ∉ site.second.edges := fun h =>
          (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
            hSecondA h
        have hne : site.second.lower ≠ site.first.lower :=
          site.first_lower_ne_second_lower.symm
        have hFirstNeSecond : first ≠ second := by
          intro h
          subst second
          exact hFirstA hSecondA
        simp [canonicalODeletionEdgeRepresentative, hFirstA, hFirstB,
          hSecondA, hSecondNotB, hne, hFirstNeSecond]
      · by_cases hSecondB : second ∈ site.second.edges
        · simp [canonicalODeletionEdgeRepresentative, hFirstA, hFirstB,
            hSecondA, hSecondB]
        · have hne : site.second.lower ≠ second := by
            intro h
            subst second
            exact hSecondB site.second.lower_mem_edges
          have hFirstNeSecond : first ≠ second := by
            intro h
            subst second
            exact hSecondB hFirstB
          simp [canonicalODeletionEdgeRepresentative, hFirstA, hFirstB,
            hSecondA, hSecondB, hne, hFirstNeSecond]
    · by_cases hSecondA : second ∈ site.first.edges
      · have hne : first ≠ site.first.lower := by
          intro h
          subst first
          exact hFirstA site.first.lower_mem_edges
        have hSecondNotB : second ∉ site.second.edges := fun h =>
          (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
            hSecondA h
        have hFirstNeSecond : first ≠ second := by
          intro h
          subst second
          exact hFirstA hSecondA
        simp [canonicalODeletionEdgeRepresentative, hFirstA, hFirstB,
          hSecondA, hSecondNotB, hne, hFirstNeSecond]
      · by_cases hSecondB : second ∈ site.second.edges
        · have hne : first ≠ site.second.lower := by
            intro h
            subst first
            exact hFirstB site.second.lower_mem_edges
          have hFirstNeSecond : first ≠ second := by
            intro h
            subst second
            exact hFirstB hSecondB
          simp [canonicalODeletionEdgeRepresentative, hFirstA, hFirstB,
            hSecondA, hSecondB, hne, hFirstNeSecond]
        · simp [canonicalODeletionEdgeRepresentative, hFirstA, hFirstB,
            hSecondA, hSecondB]

end canonicalODeletionEdgeRepresentative

/-- Canonical finite names for retained atoms. -/
private def canonicalODeletionAtomNaming {M : RawIncidence}
    (site : ODeletionSite M) :
    RetainedODeletionAtom site ≃
      AtomId (Fintype.card (RetainedODeletionAtom site)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Canonical finite names for quotient-edge representatives. -/
private def canonicalODeletionEdgeNaming {M : RawIncidence}
    (site : ODeletionSite M) :
    CanonicalODeletionEdgeRepresentative site ≃
      EdgeId (Fintype.card (CanonicalODeletionEdgeRepresentative site)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Canonical finite names for ports not based at the deleted atom. -/
private def canonicalODeletionPortNaming {M : RawIncidence}
    (site : ODeletionSite M) :
    RetainedODeletionPort site ≃
      PortId (Fintype.card (RetainedODeletionPort site)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- The canonical quotient map on source edge identities. -/
private def canonicalODeletionEdgeMap {M : RawIncidence}
    (site : ODeletionSite M) :
    M.Edge → EdgeId (Fintype.card (CanonicalODeletionEdgeRepresentative site)) :=
  fun edge => canonicalODeletionEdgeNaming site
    (canonicalODeletionEdgeRepresentative site edge)

private theorem canonicalODeletionEdgeMap_surjective {M : RawIncidence}
    (site : ODeletionSite M) :
    Function.Surjective (canonicalODeletionEdgeMap site) :=
  (canonicalODeletionEdgeNaming site).surjective.comp
    (canonicalODeletionEdgeRepresentative.surjective site)

private theorem canonicalODeletionEdgeMap_eq_iff {M : RawIncidence}
    (site : ODeletionSite M) (first second : M.Edge) :
    canonicalODeletionEdgeMap site first =
        canonicalODeletionEdgeMap site second ↔
      first = second ∨
        (first ∈ site.first.edges ∧ second ∈ site.first.edges) ∨
        (first ∈ site.second.edges ∧ second ∈ site.second.edges) := by
  rw [canonicalODeletionEdgeMap, canonicalODeletionEdgeMap]
  rw [(canonicalODeletionEdgeNaming site).injective.eq_iff]
  exact canonicalODeletionEdgeRepresentative.eq_iff site first second

/-- The two source-exact splice results extracted from admissibility. -/
private structure CanonicalODeletionSpliceChoice
    {M : RawIncidence} (site : ODeletionSite M) where
  firstResult : EdgeForm
  firstForm : OSpliceEdgeForms
    (M.edgeForm site.first.lower) (M.edgeForm site.first.upper) firstResult
  secondResult : EdgeForm
  secondForm : OSpliceEdgeForms
    (M.edgeForm site.second.lower) (M.edgeForm site.second.upper) secondResult

/-- Splice admissibility supplies exactly the two local form choices. -/
private noncomputable def CanonicalODeletionSpliceChoice.ofAdmissible
    {M : RawIncidence} {site : ODeletionSite M}
    (admissible : site.SpliceAdmissible) :
    CanonicalODeletionSpliceChoice site where
  firstResult := Classical.choose admissible.1
  firstForm := Classical.choose_spec admissible.1
  secondResult := Classical.choose admissible.2
  secondForm := Classical.choose_spec admissible.2

/-- The canonical raw target obtained by deleting the atom, quotienting the
two serial edge pairs, deleting all ports based at the atom (exactly four
under source well-formedness), and retaining
particle-line and link identities. -/
private def canonicalODeletionIncidence {M : RawIncidence}
    (site : ODeletionSite M) (choice : CanonicalODeletionSpliceChoice site) :
    RawIncidence where
  atomCount := Fintype.card (RetainedODeletionAtom site)
  edgeCount := Fintype.card (CanonicalODeletionEdgeRepresentative site)
  portCount := Fintype.card (RetainedODeletionPort site)
  lineCount := M.lineCount
  linkCount := M.linkCount
  atomKind atom := M.atomKind ((canonicalODeletionAtomNaming site).symm atom).1
  edgeForm edge :=
    let representative := (canonicalODeletionEdgeNaming site).symm edge
    if representative.1 ∈ site.first.edges then choice.firstResult
    else if representative.1 ∈ site.second.edges then choice.secondResult
    else M.edgeForm representative.1
  portEdge port := canonicalODeletionEdgeMap site
    (M.portEdge ((canonicalODeletionPortNaming site).symm port).1)
  portAtom port := canonicalODeletionAtomNaming site
    ⟨M.portAtom ((canonicalODeletionPortNaming site).symm port).1,
      ((canonicalODeletionPortNaming site).symm port).2⟩
  portSide port := M.portSide ((canonicalODeletionPortNaming site).symm port).1
  lineOfEdge edge :=
    M.lineOfEdge ((canonicalODeletionEdgeNaming site).symm edge).1

namespace CanonicalODeletionConstruction

variable {M : RawIncidence} (site : ODeletionSite M)
  (choice : CanonicalODeletionSpliceChoice site)

private abbrev target : RawIncidence :=
  canonicalODeletionIncidence site choice

@[simp] private theorem atomKind_naming (atom : RetainedODeletionAtom site) :
    (target site choice).atomKind (canonicalODeletionAtomNaming site atom) =
      M.atomKind atom.1 := by
  simp [target, canonicalODeletionIncidence]

private theorem representative_lineOfEdge (edge : M.Edge) :
    M.lineOfEdge (canonicalODeletionEdgeRepresentative site edge).1 =
      M.lineOfEdge edge := by
  by_cases hFirst : edge ∈ site.first.edges
  · rcases (show edge = site.first.lower ∨ edge = site.first.upper by
      simpa [OStrandAt.edges] using hFirst) with rfl | rfl
    · rw [canonicalODeletionEdgeRepresentative.first_lower]
    · rw [canonicalODeletionEdgeRepresentative.first_upper]
      exact site.first.serial.2.2
  by_cases hSecond : edge ∈ site.second.edges
  · rcases (show edge = site.second.lower ∨ edge = site.second.upper by
      simpa [OStrandAt.edges] using hSecond) with rfl | rfl
    · rw [canonicalODeletionEdgeRepresentative.second_lower]
    · rw [canonicalODeletionEdgeRepresentative.second_upper]
      exact site.second.serial.2.2
  · rw [canonicalODeletionEdgeRepresentative, dite_eq_right hFirst,
      dite_eq_right hSecond]

@[simp] private theorem lineOfEdge_edgeMap (edge : M.Edge) :
    (target site choice).lineOfEdge (canonicalODeletionEdgeMap site edge) =
      M.lineOfEdge edge := by
  change M.lineOfEdge
      ((canonicalODeletionEdgeNaming site).symm
        (canonicalODeletionEdgeNaming site
          (canonicalODeletionEdgeRepresentative site edge))).1 = _
  rw [Equiv.symm_apply_apply]
  exact representative_lineOfEdge site edge

@[simp] private theorem portEdge_naming (port : RetainedODeletionPort site) :
    (target site choice).portEdge (canonicalODeletionPortNaming site port) =
      canonicalODeletionEdgeMap site (M.portEdge port.1) := by
  simp [target, canonicalODeletionIncidence]

@[simp] private theorem portAtom_naming (port : RetainedODeletionPort site) :
    (target site choice).portAtom (canonicalODeletionPortNaming site port) =
      canonicalODeletionAtomNaming site
        ⟨M.portAtom port.1, port.2⟩ := by
  simp [target, canonicalODeletionIncidence]

@[simp] private theorem portSide_naming (port : RetainedODeletionPort site) :
    (target site choice).portSide (canonicalODeletionPortNaming site port) =
      M.portSide port.1 := by
  simp [target, canonicalODeletionIncidence]

@[simp] private theorem edgeForm_naming
    (representative : CanonicalODeletionEdgeRepresentative site) :
    (target site choice).edgeForm
        (canonicalODeletionEdgeNaming site representative) =
      if representative.1 ∈ site.first.edges then choice.firstResult
      else if representative.1 ∈ site.second.edges then choice.secondResult
      else M.edgeForm representative.1 := by
  simp [target, canonicalODeletionIncidence]

private theorem edgeForm_edgeMap_first (edge : M.Edge)
    (hFirst : edge ∈ site.first.edges) :
    (target site choice).edgeForm (canonicalODeletionEdgeMap site edge) =
      choice.firstResult := by
  rw [canonicalODeletionEdgeMap, edgeForm_naming]
  rw [canonicalODeletionEdgeRepresentative, dite_eq_left hFirst]
  simp [OStrandAt.edges]

private theorem edgeForm_edgeMap_second (edge : M.Edge)
    (hSecond : edge ∈ site.second.edges) :
    (target site choice).edgeForm (canonicalODeletionEdgeMap site edge) =
      choice.secondResult := by
  have hNotFirst : edge ∉ site.first.edges := fun hFirst =>
    (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
      hFirst hSecond
  rw [canonicalODeletionEdgeMap, edgeForm_naming]
  rw [canonicalODeletionEdgeRepresentative, dite_eq_right hNotFirst,
    dite_eq_left hSecond]
  have hLowerNotFirst : site.second.lower ∉ site.first.edges := fun h =>
    (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
      h site.second.lower_mem_edges
  rw [ite_eq_right hLowerNotFirst, ite_eq_left site.second.lower_mem_edges]

private theorem edgeForm_edgeMap_retained (edge : RetainedODeletionEdge site) :
    (target site choice).edgeForm (canonicalODeletionEdgeMap site edge.1) =
      M.edgeForm edge.1 := by
  have hNotFirst : edge.1 ∉ site.first.edges := by
    intro h
    apply edge.2
    rcases (show edge.1 = site.first.lower ∨ edge.1 = site.first.upper by
      simpa [OStrandAt.edges] using h) with h | h <;>
      simp [ODeletionSite.removedEdges, h]
  have hNotSecond : edge.1 ∉ site.second.edges := by
    intro h
    apply edge.2
    rcases (show edge.1 = site.second.lower ∨ edge.1 = site.second.upper by
      simpa [OStrandAt.edges] using h) with h | h <;>
      simp [ODeletionSite.removedEdges, h]
  rw [canonicalODeletionEdgeMap, edgeForm_naming]
  rw [canonicalODeletionEdgeRepresentative, dite_eq_right hNotFirst,
    dite_eq_right hNotSecond, ite_eq_right hNotFirst, ite_eq_right hNotSecond]

/-- The first target replacement is the first quotient class. -/
private def firstReplacement : (target site choice).Edge :=
  canonicalODeletionEdgeMap site site.first.lower

/-- The second target replacement is the second quotient class. -/
private def secondReplacement : (target site choice).Edge :=
  canonicalODeletionEdgeMap site site.second.lower

private theorem replacements_ne : firstReplacement site choice ≠
    secondReplacement site choice := by
  intro h
  have hkernel := (canonicalODeletionEdgeMap_eq_iff site
    site.first.lower site.second.lower).mp h
  rcases hkernel with h | h | h
  · exact site.first_lower_ne_second_lower h
  · exact (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
      h.2 site.second.lower_mem_edges
  · exact (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
      site.first.lower_mem_edges h.1

private theorem retained_edgeMap_ne_first (edge : RetainedODeletionEdge site) :
    canonicalODeletionEdgeMap site edge.1 ≠ firstReplacement site choice := by
  intro h
  rcases (canonicalODeletionEdgeMap_eq_iff site edge.1
      site.first.lower).mp h with hEq | hFirst | hSecond
  · apply edge.2
    simp [ODeletionSite.removedEdges, hEq]
  · apply edge.2
    rcases (show edge.1 = site.first.lower ∨ edge.1 = site.first.upper by
      simpa [OStrandAt.edges] using hFirst.1) with h | h <;>
      simp [ODeletionSite.removedEdges, h]
  · exact (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
      site.first.lower_mem_edges hSecond.2

private theorem retained_edgeMap_ne_second (edge : RetainedODeletionEdge site) :
    canonicalODeletionEdgeMap site edge.1 ≠ secondReplacement site choice := by
  intro h
  rcases (canonicalODeletionEdgeMap_eq_iff site edge.1
      site.second.lower).mp h with hEq | hFirst | hSecond
  · apply edge.2
    simp [ODeletionSite.removedEdges, hEq]
  · exact (Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
      hFirst.2 site.second.lower_mem_edges
  · apply edge.2
    rcases (show edge.1 = site.second.lower ∨ edge.1 = site.second.upper by
      simpa [OStrandAt.edges] using hSecond.1) with h | h <;>
      simp [ODeletionSite.removedEdges, h]

/-- Every quotient representative away from the two replacement classes is a
literally retained source edge. -/
private def oldTargetEdgeToRetained
    (edge : OldTargetEdge (target site choice)
      (firstReplacement site choice) (secondReplacement site choice)) :
    RetainedODeletionEdge site := by
  let representative := (canonicalODeletionEdgeNaming site).symm edge.1
  have hNotFirst : representative.1 ∉ site.first.edges := by
    intro hFirst
    have hRepLower : representative.1 = site.first.lower := by
      rcases (show representative.1 = site.first.lower ∨
          representative.1 = site.first.upper by
        simpa [OStrandAt.edges] using hFirst) with h | h
      · exact h
      · exact False.elim (representative.2.1 h)
    apply edge.2.1
    unfold firstReplacement
    calc
      edge.1 = canonicalODeletionEdgeNaming site representative :=
        ((canonicalODeletionEdgeNaming site).apply_symm_apply edge.1).symm
      _ = canonicalODeletionEdgeMap site site.first.lower := by
        rw [canonicalODeletionEdgeMap]
        apply congrArg (canonicalODeletionEdgeNaming site)
        apply Subtype.ext
        rw [hRepLower]
        exact congrArg Subtype.val
          (canonicalODeletionEdgeRepresentative.first_lower site).symm
  have hNotSecond : representative.1 ∉ site.second.edges := by
    intro hSecond
    have hRepLower : representative.1 = site.second.lower := by
      rcases (show representative.1 = site.second.lower ∨
          representative.1 = site.second.upper by
        simpa [OStrandAt.edges] using hSecond) with h | h
      · exact h
      · exact False.elim (representative.2.2 h)
    apply edge.2.2
    unfold secondReplacement
    calc
      edge.1 = canonicalODeletionEdgeNaming site representative :=
        ((canonicalODeletionEdgeNaming site).apply_symm_apply edge.1).symm
      _ = canonicalODeletionEdgeMap site site.second.lower := by
        rw [canonicalODeletionEdgeMap]
        apply congrArg (canonicalODeletionEdgeNaming site)
        apply Subtype.ext
        rw [hRepLower]
        exact (canonicalODeletionEdgeRepresentative.second_lower site).symm
  exact ⟨representative.1, by
    intro hRemoved
    rcases (site.mem_removedEdges_iff representative.1).mp hRemoved with
      h | h | h | h
    · exact hNotFirst (by simp [OStrandAt.edges, h])
    · exact representative.2.1 h
    · exact hNotSecond (by simp [OStrandAt.edges, h])
    · exact representative.2.2 h⟩

/-- The retained source edges are exactly the nonreplacement target edges. -/
private def survivingEdgeEquiv :
    RetainedODeletionEdge site ≃
      OldTargetEdge (target site choice)
        (firstReplacement site choice) (secondReplacement site choice) where
  toFun edge := ⟨canonicalODeletionEdgeMap site edge.1,
    retained_edgeMap_ne_first site choice edge,
    retained_edgeMap_ne_second site choice edge⟩
  invFun := oldTargetEdgeToRetained site choice
  left_inv edge := by
    apply Subtype.ext
    change ((canonicalODeletionEdgeNaming site).symm
      (canonicalODeletionEdgeMap site edge.1)).1 = edge.1
    rw [canonicalODeletionEdgeMap, Equiv.symm_apply_apply]
    have hFirst : edge.1 ∉ site.first.edges := by
      intro h
      apply edge.2
      rcases (show edge.1 = site.first.lower ∨ edge.1 = site.first.upper by
        simpa [OStrandAt.edges] using h) with h | h <;>
        simp [ODeletionSite.removedEdges, h]
    have hSecond : edge.1 ∉ site.second.edges := by
      intro h
      apply edge.2
      rcases (show edge.1 = site.second.lower ∨ edge.1 = site.second.upper by
        simpa [OStrandAt.edges] using h) with h | h <;>
        simp [ODeletionSite.removedEdges, h]
    rw [canonicalODeletionEdgeRepresentative, dite_eq_right hFirst,
      dite_eq_right hSecond]
  right_inv edge := by
    apply Subtype.ext
    change canonicalODeletionEdgeMap site
        (((canonicalODeletionEdgeNaming site).symm edge.1).1) = edge.1
    rw [canonicalODeletionEdgeMap]
    let representative := (canonicalODeletionEdgeNaming site).symm edge.1
    have hFirst : representative.1 ∉ site.first.edges := by
      intro h
      have hRepLower : representative.1 = site.first.lower := by
        rcases (show representative.1 = site.first.lower ∨
            representative.1 = site.first.upper by
          simpa [OStrandAt.edges] using h) with h | h
        · exact h
        · exact False.elim (representative.2.1 h)
      apply edge.2.1
      unfold firstReplacement
      calc
        edge.1 = canonicalODeletionEdgeNaming site representative :=
          ((canonicalODeletionEdgeNaming site).apply_symm_apply edge.1).symm
        _ = canonicalODeletionEdgeMap site site.first.lower := by
          rw [canonicalODeletionEdgeMap]
          apply congrArg (canonicalODeletionEdgeNaming site)
          apply Subtype.ext
          rw [hRepLower]
          exact congrArg Subtype.val
            (canonicalODeletionEdgeRepresentative.first_lower site).symm
    have hSecond : representative.1 ∉ site.second.edges := by
      intro h
      have hRepLower : representative.1 = site.second.lower := by
        rcases (show representative.1 = site.second.lower ∨
            representative.1 = site.second.upper by
          simpa [OStrandAt.edges] using h) with h | h
        · exact h
        · exact False.elim (representative.2.2 h)
      apply edge.2.2
      unfold secondReplacement
      calc
        edge.1 = canonicalODeletionEdgeNaming site representative :=
          ((canonicalODeletionEdgeNaming site).apply_symm_apply edge.1).symm
        _ = canonicalODeletionEdgeMap site site.second.lower := by
          rw [canonicalODeletionEdgeMap]
          apply congrArg (canonicalODeletionEdgeNaming site)
          apply Subtype.ext
          rw [hRepLower]
          exact (canonicalODeletionEdgeRepresentative.second_lower site).symm
    rw [canonicalODeletionEdgeRepresentative, dite_eq_right hFirst,
      dite_eq_right hSecond]
    exact (canonicalODeletionEdgeNaming site).apply_symm_apply edge.1

@[simp] private theorem survivingEdgeEquiv_coe (edge : RetainedODeletionEdge site) :
    (survivingEdgeEquiv site choice edge).1 =
      canonicalODeletionEdgeMap site edge.1 :=
  rfl

end CanonicalODeletionConstruction

/-! ## Honest carrier-level result -/

/-- The complete raw-incidence part of Definition 3.10 at a prescribed site.

This structure intentionally stops before layer data, initial-link data,
well-formedness, and end-edge transport.  Maximal ov-segment preservation is
not stored as a field; it is derived below from the exact raw maps. -/
structure ODeletionRawIncidenceAtSiteResult
    (source : RawIncidence) (site : ODeletionSite source) where
  target : RawIncidence
  firstReplacement : target.Edge
  secondReplacement : target.Edge
  replacements_ne : firstReplacement ≠ secondReplacement
  edgeMap : source.Edge → target.Edge
  edgeMap_first_lower : edgeMap site.first.lower = firstReplacement
  edgeMap_first_upper : edgeMap site.first.upper = firstReplacement
  edgeMap_second_lower : edgeMap site.second.lower = secondReplacement
  edgeMap_second_upper : edgeMap site.second.upper = secondReplacement
  edgeMap_surjective : Function.Surjective edgeMap
  edgeMap_eq_iff : ∀ first second,
    edgeMap first = edgeMap second ↔
      first = second ∨
        (first ∈ site.first.edges ∧ second ∈ site.first.edges) ∨
        (first ∈ site.second.edges ∧ second ∈ site.second.edges)
  atomEquiv : RetainedODeletionAtom site ≃ target.Atom
  survivingEdgeEquiv :
    RetainedODeletionEdge site ≃
      OldTargetEdge target firstReplacement secondReplacement
  survivingEdgeEquiv_coe : ∀ edge,
    (survivingEdgeEquiv edge).1 = edgeMap edge.1
  portEquiv : RetainedODeletionPort site ≃ target.Port
  lineEquiv : source.Line ≃ target.Line
  linkEquiv : source.Link ≃ target.Link
  atomKind_map : ∀ atom,
    target.atomKind (atomEquiv atom) = source.atomKind atom.1
  survivingEdgeForm_map : ∀ edge : RetainedODeletionEdge site,
    target.edgeForm (edgeMap edge.1) = source.edgeForm edge.1
  firstReplacementForm : OSpliceEdgeForms
    (source.edgeForm site.first.lower)
    (source.edgeForm site.first.upper)
    (target.edgeForm firstReplacement)
  secondReplacementForm : OSpliceEdgeForms
    (source.edgeForm site.second.lower)
    (source.edgeForm site.second.upper)
    (target.edgeForm secondReplacement)
  portAtom_map : ∀ port,
    target.portAtom (portEquiv port) =
      atomEquiv ⟨source.portAtom port.1, port.2⟩
  portSide_map : ∀ port,
    target.portSide (portEquiv port) = source.portSide port.1
  portEdge_map : ∀ port,
    target.portEdge (portEquiv port) = edgeMap (source.portEdge port.1)
  lineOfEdge_map : ∀ edge,
    target.lineOfEdge (edgeMap edge) = lineEquiv (source.lineOfEdge edge)

namespace ODeletionRawIncidenceAtSiteResult

variable {source : RawIncidence} {site : ODeletionSite source}
  (raw : ODeletionRawIncidenceAtSiteResult source site)

private theorem edgeAtAtomOnSide_map
    (atom : source.Atom) (hatom : atom ≠ site.atom)
    {side : Side} {edge : source.Edge}
    (hincidence : source.EdgeAtAtomOnSide atom side edge) :
    raw.target.EdgeAtAtomOnSide
      (raw.atomEquiv ⟨atom, hatom⟩) side (raw.edgeMap edge) := by
  rw [source.edgeAtAtomOnSide_iff] at hincidence
  rcases hincidence with ⟨port, hPortAtom, hPortSide, hPortEdge⟩
  have hRetained : source.portAtom port ≠ site.atom := by
    intro heq
    exact hatom (hPortAtom.symm.trans heq)
  let retainedPort : RetainedODeletionPort site := ⟨port, hRetained⟩
  rw [raw.target.edgeAtAtomOnSide_iff]
  refine ⟨raw.portEquiv retainedPort, ?_, ?_, ?_⟩
  · rw [raw.portAtom_map]
    apply congrArg raw.atomEquiv
    exact Subtype.ext hPortAtom
  · exact (raw.portSide_map retainedPort).trans hPortSide
  · exact (raw.portEdge_map retainedPort).trans
      (congrArg raw.edgeMap hPortEdge)

private theorem serialAt_map
    (atom : source.Atom) (hatom : atom ≠ site.atom)
    {lower upper : source.Edge} (hserial : source.SerialAt atom lower upper) :
    raw.target.SerialAt (raw.atomEquiv ⟨atom, hatom⟩)
      (raw.edgeMap lower) (raw.edgeMap upper) := by
  refine ⟨raw.edgeAtAtomOnSide_map atom hatom hserial.1,
    raw.edgeAtAtomOnSide_map atom hatom hserial.2.1, ?_⟩
  rw [raw.lineOfEdge_map, raw.lineOfEdge_map, hserial.2.2]

private theorem exists_edgeAtAtomOnSide_of_target
    (atom : raw.target.Atom) (side : Side) (edge : raw.target.Edge)
    (hincidence : raw.target.EdgeAtAtomOnSide atom side edge) :
    ∃ sourceEdge : source.Edge,
      source.EdgeAtAtomOnSide (raw.atomEquiv.symm atom).1 side sourceEdge ∧
        raw.edgeMap sourceEdge = edge := by
  rw [raw.target.edgeAtAtomOnSide_iff] at hincidence
  rcases hincidence with ⟨targetPort, hPortAtom, hPortSide, hPortEdge⟩
  let retainedPort : RetainedODeletionPort site := raw.portEquiv.symm targetPort
  refine ⟨source.portEdge retainedPort.1, ?_, ?_⟩
  · rw [source.edgeAtAtomOnSide_iff]
    refine ⟨retainedPort.1, ?_, ?_, rfl⟩
    · have hSubtype :
          (⟨source.portAtom retainedPort.1, retainedPort.2⟩ :
            RetainedODeletionAtom site) = raw.atomEquiv.symm atom := by
        apply raw.atomEquiv.injective
        exact
          calc
            raw.atomEquiv
                  ⟨source.portAtom retainedPort.1, retainedPort.2⟩ =
                raw.target.portAtom (raw.portEquiv retainedPort) :=
              (raw.portAtom_map retainedPort).symm
            _ = raw.target.portAtom targetPort := by
              rw [Equiv.apply_symm_apply]
            _ = atom := hPortAtom
            _ = raw.atomEquiv (raw.atomEquiv.symm atom) := by simp
      exact congrArg Subtype.val hSubtype
    · calc
        source.portSide retainedPort.1 =
            raw.target.portSide (raw.portEquiv retainedPort) :=
          (raw.portSide_map retainedPort).symm
        _ = raw.target.portSide targetPort := by
          rw [Equiv.apply_symm_apply]
        _ = side := hPortSide
  · calc
      raw.edgeMap (source.portEdge retainedPort.1) =
          raw.target.portEdge (raw.portEquiv retainedPort) :=
        (raw.portEdge_map retainedPort).symm
      _ = raw.target.portEdge targetPort := by
        rw [Equiv.apply_symm_apply]
      _ = edge := hPortEdge

private theorem sameMaximalOvSegment_of_edgeMap_eq
    {first second : source.Edge}
    (hmap : raw.edgeMap first = raw.edgeMap second) :
    source.SameMaximalOvSegment first second := by
  rcases (raw.edgeMap_eq_iff first second).mp hmap with
    hEq | hFirst | hSecond
  · subst second
    exact source.sameMaximalOvSegment_refl first
  · have hstrand : source.SameMaximalOvSegment
        site.first.lower site.first.upper :=
      source.sameMaximalOvSegment_of_oSerialNext
        (site.first.oSerialNext site.isO)
    have firstToLower : source.SameMaximalOvSegment first site.first.lower := by
      rcases (show first = site.first.lower ∨ first = site.first.upper by
        simpa [OStrandAt.edges] using hFirst.1) with rfl | rfl
      · exact source.sameMaximalOvSegment_refl _
      · exact source.sameMaximalOvSegment_symm hstrand
    have secondToLower : source.SameMaximalOvSegment second site.first.lower := by
      rcases (show second = site.first.lower ∨ second = site.first.upper by
        simpa [OStrandAt.edges] using hFirst.2) with rfl | rfl
      · exact source.sameMaximalOvSegment_refl _
      · exact source.sameMaximalOvSegment_symm hstrand
    exact source.sameMaximalOvSegment_trans firstToLower
      (source.sameMaximalOvSegment_symm secondToLower)
  · have hstrand : source.SameMaximalOvSegment
        site.second.lower site.second.upper :=
      source.sameMaximalOvSegment_of_oSerialNext
        (site.second.oSerialNext site.isO)
    have firstToLower : source.SameMaximalOvSegment first site.second.lower := by
      rcases (show first = site.second.lower ∨ first = site.second.upper by
        simpa [OStrandAt.edges] using hSecond.1) with rfl | rfl
      · exact source.sameMaximalOvSegment_refl _
      · exact source.sameMaximalOvSegment_symm hstrand
    have secondToLower : source.SameMaximalOvSegment second site.second.lower := by
      rcases (show second = site.second.lower ∨ second = site.second.upper by
        simpa [OStrandAt.edges] using hSecond.2) with rfl | rfl
      · exact source.sameMaximalOvSegment_refl _
      · exact source.sameMaximalOvSegment_symm hstrand
    exact source.sameMaximalOvSegment_trans firstToLower
      (source.sameMaximalOvSegment_symm secondToLower)

private theorem sameMaximalOvSegment_map_of_oSerialNext
    {lower upper : source.Edge} (hnext : source.OSerialNext lower upper) :
    raw.target.SameMaximalOvSegment
      (raw.edgeMap lower) (raw.edgeMap upper) := by
  rcases hnext with ⟨atom, hO, hserial⟩
  by_cases hatom : atom = site.atom
  · subst atom
    rcases (site.bottom_edges lower).mp hserial.1 with
      hLower | hLower <;>
    rcases (site.top_edges upper).mp hserial.2.1 with
      hUpper | hUpper
    · rw [hLower, hUpper, raw.edgeMap_first_lower,
        raw.edgeMap_first_upper]
      exact raw.target.sameMaximalOvSegment_refl _
    · have hlines := hserial.2.2
      rw [hLower, hUpper] at hlines
      exact False.elim (site.distinct_lines
        (hlines.trans site.second.serial.2.2.symm))
    · have hlines := hserial.2.2
      rw [hLower, hUpper] at hlines
      exact False.elim (site.distinct_lines
        (site.first.serial.2.2.trans hlines.symm))
    · rw [hLower, hUpper, raw.edgeMap_second_lower,
        raw.edgeMap_second_upper]
      exact raw.target.sameMaximalOvSegment_refl _
  · exact raw.target.sameMaximalOvSegment_of_oSerialNext
      ⟨raw.atomEquiv ⟨atom, hatom⟩,
        (raw.atomKind_map ⟨atom, hatom⟩).trans hO,
        raw.serialAt_map atom hatom hserial⟩

private theorem sameMaximalOvSegment_map_of_oSerialAdjacent
    {first second : source.Edge} (hadjacent : source.OSerialAdjacent first second) :
    raw.target.SameMaximalOvSegment
      (raw.edgeMap first) (raw.edgeMap second) := by
  rcases hadjacent with hforward | hbackward
  · exact raw.sameMaximalOvSegment_map_of_oSerialNext hforward
  · exact raw.target.sameMaximalOvSegment_symm
      (raw.sameMaximalOvSegment_map_of_oSerialNext hbackward)

private theorem sameMaximalOvSegment_map
    {first second : source.Edge}
    (hsame : source.SameMaximalOvSegment first second) :
    raw.target.SameMaximalOvSegment
      (raw.edgeMap first) (raw.edgeMap second) := by
  induction hsame with
  | refl => exact raw.target.sameMaximalOvSegment_refl _
  | tail hpath hstep ih =>
      exact raw.target.sameMaximalOvSegment_trans ih
        (raw.sameMaximalOvSegment_map_of_oSerialAdjacent hstep)

private theorem sameMaximalOvSegment_of_oSerialNext_map
    {first second : source.Edge}
    (hnext : raw.target.OSerialNext
      (raw.edgeMap first) (raw.edgeMap second)) :
    source.SameMaximalOvSegment first second := by
  rcases hnext with ⟨targetAtom, hTargetO, hserial⟩
  obtain ⟨lowerLift, hLowerIncidence, hLowerMap⟩ :=
    raw.exists_edgeAtAtomOnSide_of_target targetAtom .bottom
      (raw.edgeMap first) hserial.1
  obtain ⟨upperLift, hUpperIncidence, hUpperMap⟩ :=
    raw.exists_edgeAtAtomOnSide_of_target targetAtom .top
      (raw.edgeMap second) hserial.2.1
  have hSourceO :
      source.atomKind (raw.atomEquiv.symm targetAtom).1 = .O := by
    calc
      source.atomKind (raw.atomEquiv.symm targetAtom).1 =
          raw.target.atomKind
            (raw.atomEquiv (raw.atomEquiv.symm targetAtom)) :=
        (raw.atomKind_map (raw.atomEquiv.symm targetAtom)).symm
      _ = raw.target.atomKind targetAtom := by simp
      _ = .O := hTargetO
  have hLine : source.lineOfEdge lowerLift =
      source.lineOfEdge upperLift := by
    apply raw.lineEquiv.injective
    rw [← raw.lineOfEdge_map lowerLift, ← raw.lineOfEdge_map upperLift,
      hLowerMap, hUpperMap]
    exact hserial.2.2
  have hLifted : source.SameMaximalOvSegment lowerLift upperLift :=
    source.sameMaximalOvSegment_of_oSerialNext
      ⟨(raw.atomEquiv.symm targetAtom).1, hSourceO,
        hLowerIncidence, hUpperIncidence, hLine⟩
  exact source.sameMaximalOvSegment_trans
    (source.sameMaximalOvSegment_symm
      (raw.sameMaximalOvSegment_of_edgeMap_eq hLowerMap))
    (source.sameMaximalOvSegment_trans hLifted
      (raw.sameMaximalOvSegment_of_edgeMap_eq hUpperMap))

private theorem sameMaximalOvSegment_of_oSerialAdjacent_map
    {first second : source.Edge}
    (hadjacent : raw.target.OSerialAdjacent
      (raw.edgeMap first) (raw.edgeMap second)) :
    source.SameMaximalOvSegment first second := by
  rcases hadjacent with hforward | hbackward
  · exact raw.sameMaximalOvSegment_of_oSerialNext_map hforward
  · exact source.sameMaximalOvSegment_symm
      (raw.sameMaximalOvSegment_of_oSerialNext_map hbackward)

private theorem sameMaximalOvSegment_of_target
    {targetFirst targetSecond : raw.target.Edge}
    (hsame : raw.target.SameMaximalOvSegment targetFirst targetSecond) :
    ∀ (first second : source.Edge),
      raw.edgeMap first = targetFirst → raw.edgeMap second = targetSecond →
        source.SameMaximalOvSegment first second := by
  induction hsame with
  | refl =>
      intro first second hFirst hSecond
      exact raw.sameMaximalOvSegment_of_edgeMap_eq
        (hFirst.trans hSecond.symm)
  | @tail middle targetThird hpath hstep ih =>
      intro first third hFirst hThird
      obtain ⟨second, hSecond⟩ := raw.edgeMap_surjective middle
      exact source.sameMaximalOvSegment_trans
        (ih first second hFirst hSecond)
        (raw.sameMaximalOvSegment_of_oSerialAdjacent_map
          (by simpa [hSecond, hThird] using hstep))

/-- Canonical raw O-deletion preserves and reflects maximal ov-segment
membership.  No line-path well-formedness or edge-form premise is needed:
the exact atom, port, line, and edge-quotient data suffice. -/
theorem sameMaximalOvSegment_map_iff (first second : source.Edge) :
    raw.target.SameMaximalOvSegment
        (raw.edgeMap first) (raw.edgeMap second) ↔
      source.SameMaximalOvSegment first second :=
  ⟨fun h ↦ raw.sameMaximalOvSegment_of_target h first second rfl rfl,
    raw.sameMaximalOvSegment_map⟩

end ODeletionRawIncidenceAtSiteResult

/-- The canonical finite-carrier raw surgery.  No source well-formedness is
needed at this purely incidence-level boundary. -/
private def canonicalODeletionRawIncidenceAtSiteResult
    {source : RawIncidence} (site : ODeletionSite source)
    (choice : CanonicalODeletionSpliceChoice site) :
    ODeletionRawIncidenceAtSiteResult source site where
  target := canonicalODeletionIncidence site choice
  firstReplacement :=
    CanonicalODeletionConstruction.firstReplacement site choice
  secondReplacement :=
    CanonicalODeletionConstruction.secondReplacement site choice
  replacements_ne :=
    CanonicalODeletionConstruction.replacements_ne site choice
  edgeMap := canonicalODeletionEdgeMap site
  edgeMap_first_lower := rfl
  edgeMap_first_upper := by
    apply (canonicalODeletionEdgeMap_eq_iff site _ _).mpr
    exact Or.inr (Or.inl
      ⟨site.first.upper_mem_edges, site.first.lower_mem_edges⟩)
  edgeMap_second_lower := rfl
  edgeMap_second_upper := by
    apply (canonicalODeletionEdgeMap_eq_iff site _ _).mpr
    exact Or.inr (Or.inr
      ⟨site.second.upper_mem_edges, site.second.lower_mem_edges⟩)
  edgeMap_surjective := canonicalODeletionEdgeMap_surjective site
  edgeMap_eq_iff := canonicalODeletionEdgeMap_eq_iff site
  atomEquiv := canonicalODeletionAtomNaming site
  survivingEdgeEquiv :=
    CanonicalODeletionConstruction.survivingEdgeEquiv site choice
  survivingEdgeEquiv_coe :=
    CanonicalODeletionConstruction.survivingEdgeEquiv_coe site choice
  portEquiv := canonicalODeletionPortNaming site
  lineEquiv := Equiv.refl _
  linkEquiv := Equiv.refl _
  atomKind_map :=
    CanonicalODeletionConstruction.atomKind_naming site choice
  survivingEdgeForm_map :=
    CanonicalODeletionConstruction.edgeForm_edgeMap_retained site choice
  firstReplacementForm := by
    have hform := choice.firstForm
    have htarget := CanonicalODeletionConstruction.edgeForm_edgeMap_first
      site choice site.first.lower site.first.lower_mem_edges
    rw [CanonicalODeletionConstruction.firstReplacement]
    rw [htarget]
    exact hform
  secondReplacementForm := by
    have hform := choice.secondForm
    have htarget := CanonicalODeletionConstruction.edgeForm_edgeMap_second
      site choice site.second.lower site.second.lower_mem_edges
    rw [CanonicalODeletionConstruction.secondReplacement]
    rw [htarget]
    exact hform
  portAtom_map := CanonicalODeletionConstruction.portAtom_naming site choice
  portSide_map := CanonicalODeletionConstruction.portSide_naming site choice
  portEdge_map := CanonicalODeletionConstruction.portEdge_naming site choice
  lineOfEdge_map := by
    intro edge
    exact CanonicalODeletionConstruction.lineOfEdge_edgeMap site choice edge

/-- Splice admissibility unconditionally produces the full raw-incidence
surgery package. -/
noncomputable def canonicalODeletionRawIncidenceAtSiteResultOfAdmissible
    {source : RawIncidence} (site : ODeletionSite source)
    (admissible : site.SpliceAdmissible) :
    ODeletionRawIncidenceAtSiteResult source site :=
  canonicalODeletionRawIncidenceAtSiteResult site
    (CanonicalODeletionSpliceChoice.ofAdmissible admissible)

end

end Boltzmann.Molecule
