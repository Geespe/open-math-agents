from pathlib import Path
def sieve(n):
    isp = bytearray([1])*(n+1)
    isp[0]=isp[1]=0
    i=2
    while i*i<=n:
        if isp[i]:
            isp[i*i::i]=bytearray(len(isp[i*i::i]))
        i+=1
    return isp
isp = sieve(20000)
listed = [1, 2, 3, 4, 6, 16, 76, 181, 19, 31, 44, 64, 79, 86, 124, 139, 259, 269, 274, 314, 391, 404,
    484, 499, 604, 619, 691, 709, 859, 1054, 1129, 1399, 1469, 1559, 1574, 2729, 4006, 5804,
    229, 34]
print("count", len(listed), "unique", len(set(listed)))
lines = []
for k in sorted(listed):
    if k < 2:
        print(k, "skip"); continue
    m = 2*k
    best=None
    for p in range(2,m):
        if isp[p] and isp[m-p]:
            best=(p,m-p); break
    print(k, best)
    lines.append("    | exact ⟨%d, %d, by decide, by decide, by norm_num⟩" % best)
open(Path(__file__).with_name("branches.txt"),"w",encoding="utf-8").write("\n".join(lines))