#!/usr/bin/env python3
"""Check both Erdős–Lewin targets from source and perform a fresh Lean kernel replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tarfile
from tempfile import TemporaryDirectory
import time
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
UP = ROOT / "upstream"
SOURCE = "https://github.com/ben-cresswell4-crypto/erdos-1110"
REV = "25c1ef556d896db530e0aec65791ab985abbfff1"
FCSHA = "dcfa7ca3db5d975578c930a07ceb4fe03eaa857f"
FCHASH = {246:"bb02af185dba1f995172dfac3bec757f465ad0a5a4496cc93b7c906d49c265a5",
          1110:"e896601ac2e44618cc30c10ce4dfbda7ece0bcfea3973bea2dbfc736acb4463b"}
MODULES = (ROOT / "order").read_text().split() + ["Bridge1110"]
REPORTS = [s.split()[-1] for s in (ROOT / "Bridge1110.lean").read_text().splitlines() if s.startswith("#print axioms ")]
PINS = dict(line.split() for line in (ROOT / "revisions.txt").read_text().splitlines())
FLAGS = ["lean", "-j1", "-s65520", "-E", "hasSorry", "-DwarningAsError=true", "-Dformat.width=1000000"]

def require(flag, why):
    if not flag:
        raise RuntimeError(why)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def retry(fn):
    for num in range(3):
        try:
            return fn()
        except (OSError, sp.CalledProcessError):
            if num == 2:
                raise
            time.sleep(3 * (num + 1))

def manifest():
    recorded = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        p = ROOT / name
        require(p.is_file() and not p.is_symlink() and ROOT in p.resolve().parents and
                digest(p.read_bytes()) == h and name not in recorded, name)
        recorded.add(name)
    inventory = {str(f.relative_to(ROOT)) for f in ROOT.rglob('*') if f.is_file() and
                 '.git' not in f.parts and '__pycache__' not in f.parts and f.name!='SHA256SUMS'}
    require(inventory == recorded, "Inventory mismatch")

def ref(src, a, b):
    for text, marker, end in [(a,"def Gamma ","\n\n"), (b,"def Representable ","\n\n"),
            (b,"noncomputable def erdos_1110.parts.i.answer ","\n\n"),
            (b,"theorem erdos_1110.parts.i ("," := by"),(b,"theorem erdos_1110.parts.ii :"," := by")]:
        stmt = marker + text.split(marker,1)[1].split(end,1)[0] + end
        require(src.count(stmt)==1, "Definition or target mismatch " + marker)

def path(m):
    return m.replace(".", "/")+".lean"

def locate(m):
    return (ROOT if m=="Bridge1110" else UP) / path(m)

def check_upstream(tar):
    prefix="erdos-1110-"+REV+"/"
    expected={f.relative_to(UP).as_posix() for f in UP.rglob("*") if f.is_file()}
    found=set()
    # Read regular members only. No execution, filesystem extraction or Lake invocation.
    with tarfile.open(tar,mode="r:gz") as t:
        for item in t:
            name=item.name[len(prefix):]
            if name in expected:
                require(item.name.startswith(prefix) and item.isfile() and item.size<5_000_000 and
                        name not in found and (UP/name).read_bytes()==t.extractfile(item).read(),name)
                found.add(name)
    require(expected==found,"Upstream files missing")
    print("PASS exact upstream bytes including all 27 proof modules and notices")

def sources(online,local_tar=None):
    manifest()
    if online:
        with TemporaryDirectory() as td:
            tar=Path(td)/"upstream.tgz"
            retry(lambda:sp.run(["curl","-fsSL","--max-time","120","-o",str(tar),
                "https://codeload.github.com/ben-cresswell4-crypto/erdos-1110/tar.gz/"+REV],check=True))
            check_upstream(tar)
    elif local_tar:
        check_upstream(local_tar)
    require(len(MODULES)==len(set(MODULES))==28 and MODULES[-3:]==["Solution","Companion","Bridge1110"],
            "Unexpected order")
    require("Challenge" not in MODULES and not (UP/"Challenge.lean").exists(),"Challenge forbidden")
    require({path(m) for m in MODULES[:-1]}=={f.relative_to(UP).as_posix() for f in UP.rglob("*.lean")},
            "Proof inventory")
    require((UP/"lean-toolchain").read_bytes()==(ROOT/"lean-toolchain").read_bytes(),"Lean pin")
    pins={x["name"]:x["rev"] for x in json.loads((UP/"lake-manifest.json").read_text())["packages"]}
    require(pins==dict(PINS,Cli="50810f72af7618bee62fe9800dc26e806c188703"),"Package revisions")
    docs={}
    for i,h in FCHASH.items():
        doc=(ROOT/f"reference/{i}.lean.txt").read_bytes()
        require(digest(doc)==h,"FC hash "+str(i))
        docs[i]=doc.decode()
        if online:
            def pull():
                url=f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{FCSHA}/FormalConjectures/ErdosProblems/{i}.lean"
                with urlopen(url, timeout=40) as r:
                    return r.read()
            require(retry(pull)==doc,"FC reference "+str(i))
    raw=locate("Bridge1110").read_text()
    ref(raw, docs[246], docs[1110])
    for token in ("x = a ^ k * b ^ l","s.sum id = n","1 / 4","fun n ↦ ¬Representable","∀ n ∈ A, ¬Representable"):
        require(raw.count(token)==1,"Bad mutation")
        try:
            ref(raw.replace(token,"MUTATION"),docs[246],docs[1110])
        except RuntimeError:
            continue
        raise RuntimeError("Bad statement accepted "+token)
    graph={}
    imports=set()
    for mod in MODULES:
        src=locate(mod).read_text()
        code=re.sub(r"--[^\n]*","",re.sub(r"/-.*?-/", "", src,flags=re.S))
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b",code),mod)
        deps=re.findall(r"^(?:public )?import ([\w.]+)$",code,re.M)
        graph[mod]=set()
        for d in deps:
            if d.startswith("Mathlib."):
                imports.add(d)
            else:
                require(d in MODULES[:MODULES.index(mod)],"Unlisted dependency "+d)
                graph[mod].add(d)
    used={"Bridge1110"}
    for m in reversed(MODULES):
        if m in used:
            used.update(graph[m])
    require(used==set(MODULES),"Disconnected proof")
    require(REPORTS==["ErdosLewin.densities","Erdos1110.erdos_1110","ErdosLewin.full_problem",
        "FC1110.Erdos1110.complementary_table","FC1110.Erdos1110.erdos_1110.parts.i",
        "FC1110.Erdos1110.erdos_1110.parts.ii"],"Report inventory")
    print("PASS inventory, pinned references, three definitions, both exact statements, five changed source tests")
    print("Import closure",len(used),"local modules and",len(imports),"direct Mathlib imports")
    return sorted(imports)

def run(wd,*args):
    return sp.check_output(args,cwd=wd,text=True,stderr=sp.STDOUT).strip()

def checkout(dst, url, sha):
    require(re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+/?",url) and
            re.fullmatch(r"[a-f0-9]{40}",sha), "Dependency URL or revision")
    dst.mkdir(parents=True)
    run(dst,"git","init","-q")
    run(dst,"git","remote","add","origin",url)
    retry(lambda:sp.run(["git","fetch","--depth=1","--no-tags","origin",sha],cwd=dst,check=True))
    run(dst,"git","checkout","-q","--detach",sha)
    require(run(dst,"git","rev-parse","HEAD") == sha,"Bad dependency revision")
    print("Pinned", dst.name, sha)

def libraries(work,modules,local):
    require(len(PINS) == 8 and PINS["mathlib"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "Unexpected pins")
    if local:
        libs = Path(local).resolve()
        require((libs / "revisions.txt").read_bytes() == (ROOT / "revisions.txt").read_bytes(),"Cache revision list")
        require((libs / "complete").is_file() and all((libs / name).is_dir() for name in PINS), "Incomplete cache")
        print("Using existing Mathlib cache at pinned revisions")
        return [libs / name for name in PINS]
    mathlib = work / "mathlib"
    checkout(mathlib,"https://github.com/leanprover-community/mathlib4",PINS["mathlib"])
    require((mathlib/"lean-toolchain").read_text().strip() == (ROOT/"lean-toolchain").read_text().strip(),"Lean version")
    manifest_bytes = (mathlib/"lake-manifest.json").read_bytes()
    require(digest(manifest_bytes) == "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5",
            "Mathlib manifest digest")
    packages = json.loads(manifest_bytes)["packages"]
    expected = {n:r for n,r in PINS.items() if n!="mathlib"}
    # Cli is used by Lake tooling. The local proof does not import it.
    expected["Cli"] = "50810f72af7618bee62fe9800dc26e806c188703"
    require({x["name"]:x["rev"] for x in packages} == expected,"Unexpected dependency")
    dirs = [mathlib]
    for x in packages:
        dest = mathlib/".lake/packages"/x["name"]
        checkout(dest,x["url"],x["rev"])
        dirs.append(dest)
    os.environ["MATHLIB_CACHE_DIR"] = str(work/"cache")
    retry(lambda:sp.run(["lake","exe","cache","get",*modules],cwd=mathlib,check=True))
    for root in dirs:
        rev = PINS["mathlib"] if root == mathlib else expected[root.name]
        require(run(root,"git","rev-parse","HEAD") == rev,"Dependency revision changed")
        require(not run(root,"git","status","--porcelain","--untracked-files=no"),"Dependency changed")
    return [p / ".lake/build/lib/lean" for p in dirs]

def reports_ok(t):
    expect = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in REPORTS]
    return t.strip().splitlines() == expect

def proof(wd,libs):
    (wd/"Erdos1110").mkdir(parents=True)
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str,[wd,*libs]))
    for mod in MODULES:
        shutil.copyfile(locate(mod),wd/path(mod))
        result = sp.run([*FLAGS,"-o",path(mod)[:-5]+".olean",path(mod)],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if result.stdout:
            print(result.stdout)
        require(not result.returncode, "Build error in " + mod)
        print("PASS source", mod)
    require(reports_ok(result.stdout) and not reports_ok("") and not reports_ok(result.stdout.replace("propext","sorryAx",1)),
            "Axiom audit failure")
    print("PASS",len(REPORTS),"axiom reports plus two negative controls")
    raw=locate("Bridge1110").read_text().split("#print axioms",1)[0]
    for i,(before,after,error) in enumerate([
            ("1 / 4","1 / 3","Tactic `split_ifs` failed"),
            ("fun n ↦ ¬Representable","fun n ↦ Representable","Type mismatch"),
            ("∀ n ∈ A, ¬Representable","∀ n ∈ A, Representable","Type mismatch")],1):
        require(raw.count(before)==1, "Ambiguous control")
        (wd/"Altered.lean").write_text(raw.replace(before,after))
        test=sp.run([*FLAGS,"Altered.lean"],cwd=wd,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
        if test.returncode!=1 or test.stdout.count("error:")!=1 or "error: "+error not in test.stdout:
            print(test.stdout)
            raise RuntimeError("Unexpected control result "+str(i))
        print("PASS rejected target change",i, before,"->",after)
    sp.run(["leanchecker","--fresh","-v","Bridge1110"],cwd=wd,check=True)
    print("PASS kernel replay of Bridge1110 and its transitive dependencies")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-cache", type=Path, help="Prebuilt offline cache layout described in README")
    parser.add_argument("--sources-only",action="store_true",help="Offline source and reference controls only")
    parser.add_argument("--source-tar",type=Path,help="Local copy of pinned GitHub source tarball for offline comparisons")
    opt=parser.parse_args()
    modules=sources(not opt.local_cache and not opt.sources_only,opt.source_tar)
    if opt.sources_only:
        return
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in run(ROOT,"lean","--version"),"Wrong Lean")
    with TemporaryDirectory(prefix="proof1110-") as tmp:
        work=Path(tmp)
        proof(work/"fresh",libraries(work,modules,opt.local_cache))

if __name__=="__main__":
    main()
