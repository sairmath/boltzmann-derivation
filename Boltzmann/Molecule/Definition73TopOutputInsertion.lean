module

public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment
public import Boltzmann.Molecule.Definition73FixedPhaseFiber

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: legitimate insertion of one atom's outgoing phases

The local phase--time kernel returns two ordered outgoing phases, while the
associated integral only varies the literal star-edge block `E_*`.  This
module records the exact compatibility condition needed to insert
those outputs into that block while the complementary fixed-end phases stay
equal to their supplied parameters.

For a full molecule both displayed top edges lie in `E_*`, so every proposed
outgoing pair is compatible.  For a general molecule a top fixed end cannot
be changed: its requested output must already equal the corresponding fixed
parameter.  The insertion below updates only star coordinates, and its
readback theorem proves that this condition is also sufficient.

The construction is local to one displayed atom.  It does not compose atom
updates, assert that different atoms have disjoint edge coordinates, prove
measure preservation, or identify the resulting object with `Delta_n` or
equation (7.15).  In particular, a bond shared with another atom remains one
literal global edge coordinate.
-/

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## Integrated-output and fixed-parameter compatibility predicates -/

/-- Both literal top-port edges displayed by an atom presentation belong to
the integrated carrier `E_*`. -/
def Definition73TopEdgesIntegrated
    (presentation : M.Definition73AtomBranchPresentation atom) : Prop :=
  M.portEdge presentation.topFirst ∈ M.starEdges ∧
    M.portEdge presentation.topSecond ∈ M.starEdges

/-- The first displayed top edge as an actual `E_*` coordinate. -/
def firstTopStarEdge
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated) :
    Definition73StarEdge M :=
  ⟨M.portEdge presentation.topFirst, hintegrated.1⟩

/-- The second displayed top edge as an actual `E_*` coordinate. -/
def secondTopStarEdge
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated) :
    Definition73StarEdge M :=
  ⟨M.portEdge presentation.topSecond, hintegrated.2⟩

@[simp]
theorem firstTopStarEdge_val
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated) :
    (presentation.firstTopStarEdge hintegrated).1 =
      M.portEdge presentation.topFirst :=
  rfl

@[simp]
theorem secondTopStarEdge_val
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated) :
    (presentation.secondTopStarEdge hintegrated).1 =
      M.portEdge presentation.topSecond :=
  rfl

/-- In a full molecule every displayed top edge is an integrated `E_*`
coordinate. -/
theorem topEdgesIntegrated_of_full
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull) :
    presentation.Definition73TopEdgesIntegrated := by
  constructor
  · rw [hfull.starEdges_eq_edgeFinset]
    simp
  · rw [hfull.starEdges_eq_edgeFinset]
    simp

/-- The two displayed top ports of a well-formed line path have different
literal edge coordinates.  This is proved from same-side port uniqueness,
not inferred merely from the ports being distinct. -/
theorem topEdge_ne
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) :
    M.portEdge presentation.topFirst ≠
      M.portEdge presentation.topSecond := by
  intro hedge
  apply presentation.topFirst_ne_second
  exact hpath.eq_port_of_same_edge_on_side hedge
    ((M.mem_topPortsAt atom presentation.topFirst).mp
      presentation.topFirst_mem).2
    ((M.mem_topPortsAt atom presentation.topSecond).mp
      presentation.topSecond_mem).2

/-- Under well-formedness, the two certified `E_*` output coordinates are
distinct as subtype elements. -/
theorem firstTopStarEdge_ne_secondTopStarEdge
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (hintegrated : presentation.Definition73TopEdgesIntegrated) :
    presentation.firstTopStarEdge hintegrated ≠
      presentation.secondTopStarEdge hintegrated := by
  intro hedge
  exact presentation.topEdge_ne hpath (congrArg Subtype.val hedge)

/-- A proposed ordered outgoing pair is compatible with a supplied fixed-end
phase block when every displayed top edge that is fixed already has the
requested value.  Star edges impose no condition here, because they are the
coordinates that may be updated.

The universal formulation is proof-independent: different proofs that an
edge is fixed determine the same fixed-edge subtype element. -/
def Definition73OutgoingPairCompatibleWithFixed {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) : Prop :=
  (∀ hfixed : M.portEdge presentation.topFirst ∈ M.fixedEndEdges,
      outgoing.1 =
        zFixed ⟨M.portEdge presentation.topFirst, hfixed⟩) ∧
    (∀ hfixed : M.portEdge presentation.topSecond ∈ M.fixedEndEdges,
      outgoing.2 =
        zFixed ⟨M.portEdge presentation.topSecond, hfixed⟩)

/-- When both top edges are integrated, every proposed outgoing pair is
compatible with every fixed parameter block. -/
theorem outgoingPairCompatibleWithFixed_of_topEdgesIntegrated {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    presentation.Definition73OutgoingPairCompatibleWithFixed
      zFixed outgoing := by
  constructor
  · intro hfixed
    exact False.elim
      (((M.not_mem_starEdges_iff_mem_fixedEndEdges
        (M.portEdge presentation.topFirst)).mpr hfixed) hintegrated.1)
  · intro hfixed
    exact False.elim
      (((M.not_mem_starEdges_iff_mem_fixedEndEdges
        (M.portEdge presentation.topSecond)).mpr hfixed) hintegrated.2)

/-- Fullness removes every fixed-output compatibility constraint. -/
theorem outgoingPairCompatibleWithFixed_of_full {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    presentation.Definition73OutgoingPairCompatibleWithFixed
      zFixed outgoing :=
  presentation.outgoingPairCompatibleWithFixed_of_topEdgesIntegrated
    (presentation.topEdgesIntegrated_of_full hfull) zFixed outgoing

/-! ## Updates of the literal star-edge phase block -/

/-- Update the unique star coordinate whose underlying raw edge is `edge`.
If `edge` is fixed, there is no such star coordinate and this function is the
identity. -/
def definition73UpdateStarPhaseAtRawEdge {d : ℕ}
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : M.Edge) (value : PhasePoint d) :
    Definition73StarPhaseConfiguration d M :=
  fun starEdge ↦ if starEdge.1 = edge then value else zStar starEdge

@[simp]
theorem definition73UpdateStarPhaseAtRawEdge_apply_same {d : ℕ}
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : M.Edge) (hstar : edge ∈ M.starEdges)
    (value : PhasePoint d) :
    definition73UpdateStarPhaseAtRawEdge zStar edge value ⟨edge, hstar⟩ =
      value := by
  simp [definition73UpdateStarPhaseAtRawEdge]

theorem definition73UpdateStarPhaseAtRawEdge_apply_of_ne {d : ℕ}
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : M.Edge) (value : PhasePoint d)
    (other : Definition73StarEdge M) (hne : other.1 ≠ edge) :
    definition73UpdateStarPhaseAtRawEdge zStar edge value other =
      zStar other := by
  simp [definition73UpdateStarPhaseAtRawEdge, hne]

/-- Insert a compatible outgoing pair into the literal star-edge phase block.
The fixed compatibility witness is intentionally part of the interface even
though the function can only mutate star coordinates.  Well-formedness
certifies that the two displayed top edges are distinct, so neither update
silently overwrites the other.

No atomwise composition order is selected here. -/
def insertOutgoingStarPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (_hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (_hcompatible :
      presentation.Definition73OutgoingPairCompatibleWithFixed
        zFixed outgoing)
    (zStar : Definition73StarPhaseConfiguration d M) :
    Definition73StarPhaseConfiguration d M :=
  definition73UpdateStarPhaseAtRawEdge
    (definition73UpdateStarPhaseAtRawEdge zStar
      (M.portEdge presentation.topFirst) outgoing.1)
    (M.portEdge presentation.topSecond) outgoing.2

/-- If the first displayed top edge is integrated, insertion reads back the
first requested outgoing phase at that exact star coordinate. -/
@[simp]
theorem insertOutgoingStarPhase_apply_first {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (hcompatible :
      presentation.Definition73OutgoingPairCompatibleWithFixed
        zFixed outgoing)
    (zStar : Definition73StarPhaseConfiguration d M)
    (hstar : M.portEdge presentation.topFirst ∈ M.starEdges) :
    presentation.insertOutgoingStarPhase hpath zFixed outgoing hcompatible
        zStar ⟨M.portEdge presentation.topFirst, hstar⟩ = outgoing.1 := by
  simp [insertOutgoingStarPhase, definition73UpdateStarPhaseAtRawEdge,
    presentation.topEdge_ne hpath]

/-- If the second displayed top edge is integrated, insertion reads back the
second requested outgoing phase at that exact star coordinate. -/
@[simp]
theorem insertOutgoingStarPhase_apply_second {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (hcompatible :
      presentation.Definition73OutgoingPairCompatibleWithFixed
        zFixed outgoing)
    (zStar : Definition73StarPhaseConfiguration d M)
    (hstar : M.portEdge presentation.topSecond ∈ M.starEdges) :
    presentation.insertOutgoingStarPhase hpath zFixed outgoing hcompatible
        zStar ⟨M.portEdge presentation.topSecond, hstar⟩ = outgoing.2 := by
  simp [insertOutgoingStarPhase, definition73UpdateStarPhaseAtRawEdge]

/-- Insertion leaves every unrelated star edge literally unchanged. -/
theorem insertOutgoingStarPhase_apply_of_ne {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (hcompatible :
      presentation.Definition73OutgoingPairCompatibleWithFixed
        zFixed outgoing)
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : Definition73StarEdge M)
    (hneFirst : edge.1 ≠ M.portEdge presentation.topFirst)
    (hneSecond : edge.1 ≠ M.portEdge presentation.topSecond) :
    presentation.insertOutgoingStarPhase hpath zFixed outgoing hcompatible
        zStar edge = zStar edge := by
  simp [insertOutgoingStarPhase, definition73UpdateStarPhaseAtRawEdge,
    hneFirst, hneSecond]

/-! ## Exact all-edge readback and compatibility characterization -/

/-- Any all-edge phase tuple agreeing with the supplied fixed parameters can
display a proposed outgoing pair only if that pair satisfies the fixed-output
compatibility condition. -/
theorem outgoingPairCompatibleWithFixed_of_agrees {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (hagrees : Definition73AgreesWithFixed d M zFixed zEdges)
    (hread : presentation.outgoingPhasePair zEdges = outgoing) :
    presentation.Definition73OutgoingPairCompatibleWithFixed
      zFixed outgoing := by
  constructor
  · intro hfixed
    calc
      outgoing.1 = (presentation.outgoingPhasePair zEdges).1 :=
        (congrArg Prod.fst hread).symm
      _ = zEdges (M.portEdge presentation.topFirst) := rfl
      _ = zFixed ⟨M.portEdge presentation.topFirst, hfixed⟩ :=
        hagrees ⟨M.portEdge presentation.topFirst, hfixed⟩
  · intro hfixed
    calc
      outgoing.2 = (presentation.outgoingPhasePair zEdges).2 :=
        (congrArg Prod.snd hread).symm
      _ = zEdges (M.portEdge presentation.topSecond) := rfl
      _ = zFixed ⟨M.portEdge presentation.topSecond, hfixed⟩ :=
        hagrees ⟨M.portEdge presentation.topSecond, hfixed⟩

/-- After gluing the fixed block back in, a legitimate star insertion reads
back exactly the proposed ordered outgoing pair through C328's literal
all-edge reader. -/
theorem outgoingPhasePair_glue_insertOutgoingStarPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (hcompatible :
      presentation.Definition73OutgoingPairCompatibleWithFixed
        zFixed outgoing)
    (zStar : Definition73StarPhaseConfiguration d M) :
    presentation.outgoingPhasePair
        (definition73GlueFixedPhase d M zFixed
          (presentation.insertOutgoingStarPhase hpath zFixed outgoing
            hcompatible zStar)) = outgoing := by
  apply Prod.ext
  · by_cases hstar : M.portEdge presentation.topFirst ∈ M.starEdges
    · let edge : Definition73StarEdge M :=
        ⟨M.portEdge presentation.topFirst, hstar⟩
      calc
        (presentation.outgoingPhasePair
          (definition73GlueFixedPhase d M zFixed
            (presentation.insertOutgoingStarPhase hpath zFixed outgoing
              hcompatible zStar))).1 =
            definition73GlueFixedPhase d M zFixed
              (presentation.insertOutgoingStarPhase hpath zFixed outgoing
                hcompatible zStar) edge.1 := rfl
        _ = presentation.insertOutgoingStarPhase hpath zFixed outgoing
              hcompatible zStar edge := by
            exact definition73GlueFixedPhase_apply_star d M zFixed _ edge
        _ = outgoing.1 := by
            exact presentation.insertOutgoingStarPhase_apply_first hpath
              zFixed outgoing hcompatible zStar hstar
    · let edge : Definition73FixedEdge M :=
        ⟨M.portEdge presentation.topFirst,
          (M.not_mem_starEdges_iff_mem_fixedEndEdges
            (M.portEdge presentation.topFirst)).mp hstar⟩
      calc
        (presentation.outgoingPhasePair
          (definition73GlueFixedPhase d M zFixed
            (presentation.insertOutgoingStarPhase hpath zFixed outgoing
              hcompatible zStar))).1 =
            definition73GlueFixedPhase d M zFixed
              (presentation.insertOutgoingStarPhase hpath zFixed outgoing
                hcompatible zStar) edge.1 := rfl
        _ = zFixed edge := by
            exact definition73GlueFixedPhase_apply_fixed d M zFixed _ edge
        _ = outgoing.1 := by
            exact (hcompatible.1 edge.2).symm
  · by_cases hstar : M.portEdge presentation.topSecond ∈ M.starEdges
    · let edge : Definition73StarEdge M :=
        ⟨M.portEdge presentation.topSecond, hstar⟩
      calc
        (presentation.outgoingPhasePair
          (definition73GlueFixedPhase d M zFixed
            (presentation.insertOutgoingStarPhase hpath zFixed outgoing
              hcompatible zStar))).2 =
            definition73GlueFixedPhase d M zFixed
              (presentation.insertOutgoingStarPhase hpath zFixed outgoing
                hcompatible zStar) edge.1 := rfl
        _ = presentation.insertOutgoingStarPhase hpath zFixed outgoing
              hcompatible zStar edge := by
            exact definition73GlueFixedPhase_apply_star d M zFixed _ edge
        _ = outgoing.2 := by
            exact presentation.insertOutgoingStarPhase_apply_second hpath
              zFixed outgoing hcompatible zStar hstar
    · let edge : Definition73FixedEdge M :=
        ⟨M.portEdge presentation.topSecond,
          (M.not_mem_starEdges_iff_mem_fixedEndEdges
            (M.portEdge presentation.topSecond)).mp hstar⟩
      calc
        (presentation.outgoingPhasePair
          (definition73GlueFixedPhase d M zFixed
            (presentation.insertOutgoingStarPhase hpath zFixed outgoing
              hcompatible zStar))).2 =
            definition73GlueFixedPhase d M zFixed
              (presentation.insertOutgoingStarPhase hpath zFixed outgoing
                hcompatible zStar) edge.1 := rfl
        _ = zFixed edge := by
            exact definition73GlueFixedPhase_apply_fixed d M zFixed _ edge
        _ = outgoing.2 := by
            exact (hcompatible.2 edge.2).symm

/-- The fixed-output compatibility predicate is exact: it holds precisely
when some integrated star configuration, with the fixed block glued back in,
has the requested literal outgoing coordinates. -/
theorem exists_starPhase_outgoingPhasePair_glue_eq_iff {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    (∃ zStar : Definition73StarPhaseConfiguration d M,
        presentation.outgoingPhasePair
          (definition73GlueFixedPhase d M zFixed zStar) = outgoing) ↔
      presentation.Definition73OutgoingPairCompatibleWithFixed
        zFixed outgoing := by
  constructor
  · rintro ⟨zStar, hread⟩
    exact presentation.outgoingPairCompatibleWithFixed_of_agrees zFixed
      outgoing (definition73GlueFixedPhase d M zFixed zStar)
      (definition73GlueFixedPhase_agrees d M zFixed zStar) hread
  · intro hcompatible
    exact ⟨presentation.insertOutgoingStarPhase hpath zFixed outgoing
        hcompatible (fun _ ↦ 0),
      presentation.outgoingPhasePair_glue_insertOutgoingStarPhase hpath
        zFixed outgoing hcompatible (fun _ ↦ 0)⟩

/-- A requested change at a fixed first top edge is impossible in the
fixed-parameter fiber. -/
theorem not_exists_starPhase_outgoingPhasePair_glue_eq_of_first_fixed_ne
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (hfixed : M.portEdge presentation.topFirst ∈ M.fixedEndEdges)
    (hne : outgoing.1 ≠
      zFixed ⟨M.portEdge presentation.topFirst, hfixed⟩) :
    ¬ ∃ zStar : Definition73StarPhaseConfiguration d M,
        presentation.outgoingPhasePair
          (definition73GlueFixedPhase d M zFixed zStar) = outgoing := by
  rintro ⟨zStar, hread⟩
  have hcompatible :=
    presentation.outgoingPairCompatibleWithFixed_of_agrees zFixed outgoing
      (definition73GlueFixedPhase d M zFixed zStar)
      (definition73GlueFixedPhase_agrees d M zFixed zStar) hread
  exact hne (hcompatible.1 hfixed)

/-- A requested change at a fixed second top edge is impossible in the
fixed-parameter fiber. -/
theorem not_exists_starPhase_outgoingPhasePair_glue_eq_of_second_fixed_ne
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (hfixed : M.portEdge presentation.topSecond ∈ M.fixedEndEdges)
    (hne : outgoing.2 ≠
      zFixed ⟨M.portEdge presentation.topSecond, hfixed⟩) :
    ¬ ∃ zStar : Definition73StarPhaseConfiguration d M,
        presentation.outgoingPhasePair
          (definition73GlueFixedPhase d M zFixed zStar) = outgoing := by
  rintro ⟨zStar, hread⟩
  have hcompatible :=
    presentation.outgoingPairCompatibleWithFixed_of_agrees zFixed outgoing
      (definition73GlueFixedPhase d M zFixed zStar)
      (definition73GlueFixedPhase_agrees d M zFixed zStar) hread
  exact hne (hcompatible.2 hfixed)

/-- After gluing, an unrelated star edge still has its original phase. -/
theorem glue_insertOutgoingStarPhase_apply_of_ne {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (hcompatible :
      presentation.Definition73OutgoingPairCompatibleWithFixed
        zFixed outgoing)
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : Definition73StarEdge M)
    (hneFirst : edge.1 ≠ M.portEdge presentation.topFirst)
    (hneSecond : edge.1 ≠ M.portEdge presentation.topSecond) :
    definition73GlueFixedPhase d M zFixed
        (presentation.insertOutgoingStarPhase hpath zFixed outgoing
          hcompatible zStar) edge.1 = zStar edge := by
  rw [definition73GlueFixedPhase_apply_star]
  exact presentation.insertOutgoingStarPhase_apply_of_ne hpath zFixed
    outgoing hcompatible zStar edge hneFirst hneSecond

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
