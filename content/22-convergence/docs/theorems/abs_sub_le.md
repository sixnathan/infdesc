`abs_sub_le a b c : |a - c| ≤ |a - b| + |b - c|` — the triangle inequality for distances, going from `a` to `c` via `b`.

Typical use, with a sequence term as the stopover: `have ht := abs_sub_le L (a n) M`.
