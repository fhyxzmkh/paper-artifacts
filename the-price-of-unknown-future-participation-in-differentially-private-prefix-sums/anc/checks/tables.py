"""Reproduce the values of both tables in the order printed."""
from finite import test, burst_row, covariance
from replay import DATA, OUT, run
import numpy as np
import json

def tables():
    test()
    for t in [128,1024]:
        for k in [4,8]:
            row = burst_row(t,k)
            print(t,k, "causal upper %.3f, blind lower %.3f, savings >= %.2f%%" %
                  (np.ceil(1000*row["causal_upper"])/1000, np.floor(1000*row["blind_lower"])/1000, row["floor_basis_points"]/100))
    inputs = json.loads(DATA.read_text(encoding="utf8"))
    result = run(inputs)
    OUT.write_text(json.dumps(result,indent=2)+"\\n",encoding="utf8")
    for window, stats in zip(inputs["windows"],result["results"]):
        def trace(path):
            rows = [{j for j,support in enumerate(path) if t in support} for t in range(10)]
            return np.trace(covariance(rows,stats["k"]))
        sparse = max(map(trace,window["supports"]))
        bounds = [stats[key] for key in ("blind","causal","oracle")]
        b,c,o = [(v["lower"]+v["upper"])/2 for v in bounds]
        print("offset %d, K %d, B %.2f, C %.2f, O %.2f, savings %.2f%%, sparse %.2f" %
              (stats["start"], stats["k"],b,c,o,100*(1-c/b),sparse))
        for v in bounds+stats["per_path"]:
            assert 0 <= (v["upper"]-v["lower"])/v["lower"] < 1.4e-5

if __name__ == "__main__":
    tables()
