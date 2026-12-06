"""Small shared source emitters for the exact ordered physical pair checks."""


def search_tree(entries):
    """A balanced lookup on sorted distinct original neighbor indices."""
    if not entries:
        return "0"
    if len(entries) == 1:
        j, word = entries[0]
        return f"(if j = {j} then {hex(word)} else 0)"
    mid = len(entries)//2
    return f"(if j < {entries[mid][0]} then {search_tree(entries[:mid])} else {search_tree(entries[mid:])})"


def join_proofs(proofs):
    """Join adjacent checked intervals, without reducing their checks."""
    if not proofs:
        raise ValueError("cannot join an empty proof list")
    if len(proofs) == 1:
        return proofs[0]
    mid = len(proofs)//2
    return f"(join {join_proofs(proofs[:mid])} {join_proofs(proofs[mid:])})"
