from pathlib import Path
import shutil,sys
w,t=map(Path,sys.argv[1:3]);out=t/'native-color-overlay';exp=Path('pursuits/mub6/experiments/export_sc175_color_cover.py');base=Path('pursuits/mub6/sources/no-four-mubs/sc175')
(out/exp.parent).mkdir(parents=True,exist_ok=True);(out/base).mkdir(parents=True,exist_ok=True)
shutil.copy2(t/'ColorReleased.lean',out/base/'Released.lean')
s=(w/exp).read_text()
insert='''def release_consumer(upstream, output):
    """Replace the clique proof in Graph2 while keeping the forty-one physical edge ranges."""
    path = Path(ROWS).with_name("Graph2.lean").as_posix()
    source = subprocess.check_output(["git", "-C", str(upstream), "show", f"{RELEASE}:{path}"])
    if hashlib.sha256(source).hexdigest() != "eb55f97feccb1b8c6be501848a666a01414ffdadb78b57d974c298af86725d8b":
        raise ValueError("different released graph consumer")
    text = source.decode()
    cliques = "".join(f"import KernelAtlas.X.SC175.Clq{i:02}\\n" for i in range(11))
    if text.count(cliques) != 1:
        raise ValueError("incomplete set of released clique imports")
    text = text.replace(cliques, "import KernelAtlas.X.SC175.ColorCertificate.Released\\n")
    doc = text.index("/-- The clique step:")
    stmt = text.index("theorem cliqueOK2", doc)
    body = text.index("  noTwo_of_pairs ", stmt)
    end = text.index("\\n\\n", body)
    text = (text[:doc] + "/-- Six removal rounds exclude two compatible six-cliques in the released label graph. -/\\n"
            + text[stmt:body] + "  ColorCertificate.noTwoReleased" + text[end:])
    folder = output / "KernelAtlas/X/SC175"
    shutil.copy2(STORED.parent / "Released.lean", folder / "ColorCertificate/Released.lean")
    (folder / "Graph2.lean").write_text(text)


'''
s=s.replace('if __name__ == "__main__":',insert+'if __name__ == "__main__":')
s=s.replace('    parser.add_argument("--standalone"', '    mode = parser.add_mutually_exclusive_group()\n    mode.add_argument("--release-graph", action="store_true",\n                      help="also emit the adapter and Graph2 from the original complete geometric project")\n    mode.add_argument("--standalone"')
s+='    if args.release_graph:\n        release_consumer(args.upstream, args.output)\n'
(out/exp).write_text(s)
