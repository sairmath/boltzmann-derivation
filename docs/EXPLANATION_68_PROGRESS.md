# Explanation batch 68: original shapes of actual later pieces

Every atom of a later native piece now has exactly the degree of its
original piece under the literal double atom decoder. A native Two
singleton maps to an original Two singleton: C-fixed ports are lifted
through the proved actual owned-port correspondence, later C-fixed status
is transported, and the same fixed side is retained. Original regularity
supplies the O condition; no equality of individual O-port forms is used.

A native later piece bond maps to an original piece bond using the
literal endpoint/port decoders and batch 67's live-segment result. This
and exact piece degrees map ThirtyThree pieces. For ThirtyThreeA, the
definition's intermediate native erase is exactly an additional deletion
of the decoded atom from the same actual output. The existing Two result
applies to that precise state. No MONO property or fresh execution at the
intermediate state is assumed.

`p1218_stageFour_second_free_piece_shapes` collects the result for every
piece allowed by the actual DOWN producer: its original image is Two,
Three, Four, or ThirtyThreeA. Four status is equivalent in both directions;
decoder injectivity reflects singleton carriers, so the later replay can
preserve exact counts rather than merely an upper bound.

The existing private literal-output decoding theorem was made public
under `p1218_actual_output_literal_decoders` without altering its proof.
Its original second-output consumer still has the same statement.

The changed decoder module and three new modules passed strict pinned
Lean 4.32.1 compilation. Targeted trust-zero axiom checks cover all six new
public declarations and the changed original consumer; each uses only
`propext`, `Classical.choice`, and `Quot.sound`. Default budgets and
linters remain enabled and cached dependencies were reused.

This batch closes later native piece-shape transport to the original
state. The original run carrying the same actual execution's entire
trace, a combined actual operation branch, loss accounting, and Stage 4
iteration/error-top still need to be assembled. Chapters 12--13 are not
claimed closed.
