"""Reference implementation of the paired affine replay, using implicit banks.

The caller supplies two identical chronological iterables and already-filled
banks. Bank contents can be arbitrary residues; this function restores them.
The stream length must be twice the bank length, itself a power of two.
"""
from collections.abc import Iterable, MutableSequence, Sequence

P = 4_630_511_617
I = 2_892_246_839
HALF = (P + 1) // 2


def prefix(bank: Sequence[int], count: int) -> int:
    """Sum of the first count virtual differences."""
    cap, idx = len(bank), 1
    all_sum, result = bank[0], 0
    while cap > 1:
        half = cap // 2
        left = bank[idx]
        if count <= half:
            all_sum, idx = left, 2 * idx
        else:
            count -= half
            result += left
            all_sum, idx = all_sum - left, 2 * idx + 1
        cap = half
    return (result + (all_sum if count else 0)) % P


def point_add(bank: MutableSequence[int], index: int, delta: int) -> None:
    cap, node = len(bank), 1
    bank[0] = (bank[0] + delta) % P
    while cap > 1:
        half = cap // 2
        if index < half:
            bank[node] = (bank[node] + delta) % P
            node *= 2
        else:
            index -= half
            node = 2 * node + 1
        cap = half


def step_add(bank: MutableSequence[int], cut: int, amount: int) -> None:
    point_add(bank, 0, -amount)
    if cut < len(bank):
        point_add(bank, cut, 2 * amount)


def exact_f2(first: Iterable[int], second: Iterable[int],
             banks: Sequence[MutableSequence[int]], length: int) -> int:
    """The second stream must replay the first in the same order."""
    if not banks or length < 2 or length * length >= P:
        raise ValueError("nonempty banks and length^2 below the modulus required")
    cap = len(banks[0])
    if cap == 0 or cap & (cap - 1) or 2 * cap != length:
        raise ValueError("bank length must be a power of two and half the stream length")
    if any(len(bank) != cap for bank in banks):
        raise ValueError("bank lengths differ")
    acc = length
    for pass_idx, stream in enumerate((first, second)):
        for t, symbol in enumerate(stream):
            q, odd = divmod(symbol, 2)
            if not 0 <= q < len(banks):
                raise ValueError("symbol outside the paired alphabet")
            bank = banks[q]
            a, b = (I, -I * HALF % P) if odd else (1, HALF)
            j, e = divmod(t, 2)
            if pass_idx == 0:
                step_add(bank, j + e, b)
                acc = (acc + 2 * a * prefix(bank, j + 1)) % P
            else:
                acc = (acc - 2 * a * prefix(bank, j + 1)) % P
                step_add(bank, j + e, -b)
    return acc
