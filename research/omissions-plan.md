# Which single edits matter after allowing replacements?

The [distinct-reading enumeration](results/runs/projected/partitions.tsv) gives an unexpected lead. Outside the union for one substitution in either unit, every new short reading has bit 7 set and bits 2, 3, 4, 6 and 8 clear. Test an explanation for all four settings in Lean. Edits here allow exactly one insertion, deletion, substitution or adjacent swap in either unit, or the literal pair. Both terms must occur disjointly in the same Y, in either order. There is no assumption about numbers or the meaning of the pair.

The conjecture is that the entire additional set consists of readings admitting **INHES** or **INCES**. More specifically, take [the one-substitution rule](../src/Zodiac/Amend/Statements.lean) as given. Among readings that fail it, require the ordinary constraints for the fixed pair, D absent on doubled signs, and one of the following. Sign labels are the transcription characters. Positions start at one.

* The first short letter is S, H is absent and C occurs. Every common singleton occurs and L is present in the root. Try placing INHES at 15 with RADIANS at 20. The strict rule excludes O from the root, and failure of the C replacement excludes O at the two remaining signs. Compare with the six five-link cases where the final H replacement already works.
* Both C and H occur, the four initial letters read LINH, OINH, LINC or OINC, and the symbol 0 reads E. With six links, K must read S. Try placing INHES or INCES at 27. In the five-link case a prefix ending in C may already permit an H replacement through a different suffix.

Show directly why no other spelling can add a short reading. Track every possible placement that could account for an exception before constructing the two witnesses. Compare the predicted counts of 19,194 + 1,316 with five links and 2,160 + 112 with six. With a minimum of one sign per letter in both inventories, only the second case should survive, with 2,356 and 152 respective readings. These numbers were observed before this proof attempt.

