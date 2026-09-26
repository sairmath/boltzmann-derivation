# Explanation batch 64: later states on the same actual outputs

The actual standalone output now preserves canonical port forms and
degrees for any atom state pulled back through its literal atom decoder.
The proof constructs the actual complete-component restriction internally.
Every atom on a retained maximal ov-segment is retained, and every port
owned by a retained atom is retained. Segment membership is mapped and
reflected using the existing restriction geometry. No state or degree
correspondence is assumed.

For the actual free output, deleting selected atoms from that same output
preserves the source fixed-port predicate and the source degree after the
deletion. This composes the new restriction law with the already proved
raw selected-cut deletion law. It does not replace the output by a new
cut or choose a different execution.

The existing equality of newly fixed port sets also extends the first
actual complement cut's initial degree and C-fixed comparisons to every
surviving original atom. The existing broken-segment proof is reused.

Composing the two actual output decoders gives the later degree on the
same second standalone free output: after deletion of any `D` contained
in the selected part, each surviving atom has exactly its original degree
in `S \ D`. The C-fixed predicate agrees at the literal twice-decoded
port. No general equality of individual O-port forms is asserted.

All four new source modules passed pinned Lean 4.32.1 with trust zero,
warnings as errors, auto-implicit disabled, and default proof budgets.
The eight new public declarations passed targeted axiom audit using only
`propext`, `Classical.choice`, and `Quot.sound`. Existing object files were
reused; no historical sweep or package rebuild was run.

These results close the later degree and C-fixed state comparisons. The
full later piece/output correspondence, same-execution original Four/loss
accounting, family aggregation, Stage 4 iteration/error-top, and remaining
Chapter 12--13 obligations are still open.
