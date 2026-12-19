"""Run reproducible checks from the source directory or from elsewhere."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse
import subprocess
import os
import sys

ROOT=Path(__file__).resolve().parent

def run(label,cmd,reference):
    print("Checking",label,flush=True)
    result=subprocess.run(cmd,cwd=ROOT,stdout=subprocess.PIPE,check=True,text=True)
    msg=result.stdout.strip()
    if "PASS" not in msg:
        raise RuntimeError(msg)
    # Different C libraries may display the last digit of a float differently.
    ref=(ROOT/reference).read_text(encoding="utf-8-sig").strip()
    if msg!=ref:
        if label!="check.py" or msg.splitlines()[-1]!=ref.splitlines()[-1]:
            raise RuntimeError("Transcript differs for "+label+"\n"+msg)
        print("Rounded display differed. Check the transcript manually.\n"+msg)
    print(msg.splitlines()[-1],flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true",help="also run Newton and both GMP root checks and the scale-elimination check")
    a=p.parse_args()
    sums=ROOT/"SHA256SUMS"
    if sums.is_file():
        for line in sums.read_text(encoding="ascii").splitlines():
            digest,name=line.split("  ",1)
            if sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
                raise RuntimeError("Checksum differs for "+name)
        print("All listed checksums match.",flush=True)
    def python_check(stem,transcript=None):
        run(stem+".py",[sys.executable,stem+".py"],(transcript or stem)+".txt")
    python_check("constants")
    python_check("check","verification")
    python_check("remaining")
    if a.full:
        python_check("cross")
        python_check("newton")
    with TemporaryDirectory(prefix="jes-check-") as folder:
        for name in (["finite","roots","direct"] if a.full else ["finite"]):
            exe=Path(folder)/(name+(".exe" if os.name=="nt" else ""))
            cmd=[os.getenv("CXX","g++"),"-std=c++17","-O3",name+".cpp"]
            if name!="finite":
                cmd+=["-lgmp"]
            subprocess.run(cmd+["-o",str(exe)],cwd=ROOT,check=True)
            run(name+".cpp",[str(exe)],name+".txt")
    print("PASS: all requested numerical checks. External mathematical inputs are outside this test.")

if __name__=="__main__":
    main()
