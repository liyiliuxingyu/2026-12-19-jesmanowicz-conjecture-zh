"""Extra Runge checks independent of the spectral height bound."""
import json
from math import gcd
from pathlib import Path

import verify_certificates as checks
import intervals


def main():
    ledger = json.loads(Path(__file__).with_name("extended.json").read_text(encoding="utf-8"),
                        object_pairs_hook=checks.unique_pairs)
    checks.require(len(ledger) == 269)
    for z in range(9, 13):
        checks.W_BOUND = 1 << {9: 26, 10: 29, 11: 29, 12: 31}[z]
        regular = []
        extra = 0
        for t in range(z+1, 2*z):
            for s in range(z - z//gcd(t, z) + 1, z):
                if (s, z, t) == (11, 12, 13):
                    print("Checking 64 of 65 signatures at z=12. The height argument covers (11,12,13).")
                    continue
                poly = ledger.pop(f'{s}-{z}-{t}')
                if (z, t) == (12, 13):
                    intervals.test(s, poly)
                    extra += 1
                else:
                    regular.append(checks.verify(s, z, t, poly))
        terms, J, K, values, ratios = zip(*regular)
        print(f"z={z}  regular cases={len(regular)}  modular cases={extra}  "
              f"regular terms={sum(terms)}  max J={max(J)}  max K={max(K)}  "
              f"max bound (millionths, rounded up)={-(-10**6*max(values)//1)}  "
              f"max ratio (millionths, rounded up)={-(-10**6*max(ratios)//1)}", flush=True)
    checks.require(not ledger)
    print("Additional certificates passed.")


if __name__ == '__main__':
    main()
