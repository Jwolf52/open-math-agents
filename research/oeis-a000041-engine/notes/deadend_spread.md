
## 2026-12-01: golden-block start estimate was too hopeful
The estimate "start near block 2^16" assumed about 0.05 k coins per block (all indices with p(n)+2 coprime to 35).
That density needs p(n) to be equidistributed mod 5 and 7, which is not known.
The proved supply (Supply.lean) uses only indices 35m+19: at least (k-1)/1225 - 3 coins in block k.
Model (startmodel.py): proved supply gives start near group 27 (h about 6.5e7); best possible with 35m+19 (about k/500) gives group 24 (h about 8e6).

## 2026-12-01 corrections
- Lg 1 = 2g for block 0 breaks Chain (v 0 <= u 234). Use a new first coin w0 = p(8208)+2 instead.
- CondO with C = 3 is very probably false: a size group has about 16^j pairs, not 4^j.
- Short-interval results for p(n) mod 5 or 7: none known (step 4). Ono's sqrt(X)/log X counts are too sparse.
