def lean_slab_parts(a, b, hints, cuts):
    """Compose short source runs for dense bins, leaving any unused suffix abstract."""
    name = f"Slab{a:02}_{b:02}"
    if len(cuts) != 12**3 + 1 or cuts[0] != 0 or cuts[-1] != len(hints) or sorted(cuts) != cuts:
        raise ValueError("invalid source-bin stream boundaries")
    lines = [
        "import MUB6Joint.HintOwners", "import MUB6Joint.HintTangentData", "import KernelAtlas.Tangent2L",
        "import Lean.Util.CollectAxioms", "", "set_option autoImplicit false", "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0", f"namespace MUB6Joint.Seed0Native.{name}",
        "open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check", "",
        "private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}",
        "    (first : f v start = some next) (rest : allH vs f next = some final) :",
        "    allH (v::vs) f start = some final := by",
        "  change (f v start).bind (allH vs f) = some final", "  rw [first]", "  exact rest", "",
    ]

    def emit(path, start, cells):
        tag = "root" + "".join(f"_{v}" for v in path)
        n = len(path)
        parent = "root" + "".join(f"_{v}" for v in path[:-1])
        depth = n + 2
        check = f"run_{parent} T{depth}_{path[-1]}" if n else "top3L cfg t2cfg MUB6Joint.HintOwners.hinted " + \
            f"((cfg.W0.add T1_{a}.v).add T2_{b}.v) T1_{a} T2_{b} L3 L4 L5"
        first, last = cuts[start], cuts[start+cells]
        if n and (last-first <= 256 or n == 3):
            words = ", ".join(map(str,hints[first:last]))
            lines.extend([f"private def feed_{tag} (tail : List ℕ) := [{words}] ++ tail",
                          f"private theorem ok_{tag} (tail : List ℕ) : {check} (feed_{tag} tail) = some tail := by rfl", ""])
            return tag
        roots = [f"T1_{a}", f"T2_{b}"] + [f"T{i+3}_{v}" for i,v in enumerate(path)]
        acc = "cfg.W0"
        for root in [*roots,"v"]:
            acc = f"({acc}.add {root}.v)"
        head = ["top4L","top5L","binL"][n] + " cfg t2cfg MUB6Joint.HintOwners.hinted"
        if n == 2:
            head += " 3"
        expr = " ".join([head,acc,*roots,"v",*["L4 L5","L5",""][n].split()])
        lines.extend([f"private noncomputable def run_{tag} (v : CT) : List ℕ → Option (List ℕ) :=", f"  {expr}", ""])
        children = [emit((*path,j), start+j*(cells//12), cells//12) for j in range(12)]
        supply = "tail"
        for child in reversed(children):
            supply = f"(feed_{child} {supply})"
        lines.extend([f"private def feed_{tag} (tail : List ℕ) := {supply}",
                      f"private theorem ok_{tag} (tail : List ℕ) : {check} (feed_{tag} tail) = some tail := by",
                      f"  have h12 : allH [] run_{tag} tail = some tail := rfl"])
        lines.extend(f"  have h{j} := prepend (f := run_{tag}) (ok_{children[j]} _) h{j+1}" for j in reversed(range(12)))
        lines.extend(["  exact h0",""])
        return tag

    emit((), 0, 12**3)
    lines.extend(["def hints : List ℕ := feed_root []", "",
                  "/-- Every original top-level bin accepts its portion of the source hint stream. -/",
                  f"theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_{a} T2_{b} L3 L4 L5 hints = true :=",
                  "  congrArg Option.isSome (ok_root [])", "", "#print axioms checked", "run_cmd do",
                  "  for ax in ← Lean.collectAxioms ``checked do",
                  '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
                  "", f"end MUB6Joint.Seed0Native.{name}", ""])
    return "\n".join(lines)
