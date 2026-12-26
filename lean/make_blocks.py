"""Produce explicit Lean tables. Python only proposes certificates.
Lean checks adjacency, all boundaries and lower bounds, and all witnesses."""
from itertools import combinations
from pathlib import Path

def generate(A):
    label='A' if A else 'B'
    q, m, c, t = (5,40,8,16) if A else (4,35,9,13)
    edges=[set() for _ in range(m)]
    def join(i,j):
        assert i!=j and i not in edges[j]
        edges[i].add(j)
        edges[j].add(i)
    for i,j in combinations(range(c),2):
        if A or (i,j) not in ((0,8),(1,8),(2,5),(3,6),(4,7)):join(i,j)
    labels=list(combinations(range(1,6),2)) if A else [
        (1,2),(3,4),(1,3),(2,4),(1,4),(2,3),(1,2),(3,4)]
    roots=[c,c+t]
    for a,r in enumerate(roots):
        for i in range(2+3*a,5+3*a):join(r,i)
        if not A:join(r,8)
        for i,j in combinations(range(r,r+q+1),2):join(i,j)
        for i,l in enumerate(labels):
            d=r+1+q+i
            for x in l:join(r+x,d)
            for j in range(i):
                if (set(l)&set(labels[j]) if A else i//2!=j//2):join(d,r+1+q+j)
    def nb(W):
        return set.union(*(edges[v] for v in W))-set(W)
    def form(xs):
        return '['+','.join(map(str,sorted(xs)))+']'
    # In either arm start with the cut forcing the root, then the cut
    # forcing a singleton. The remaining cuts correspond to label subsets.
    def cuts(r):
        arm=set(range(r,r+t))
        ds=set(range(r+1+q,r+t))
        a=[arm-{r},ds]
        if A:
            for size in (2,3,4):
                for U in combinations(range(1,6),size):
                    a.append({r+q+1+i for i,x in enumerate(labels) if set(x)<=set(U)})
        else:
            a.extend([{x} for x in sorted(ds)])
        return a
    left,right=[set(range(r,r+t)) for r in roots]
    core=[left,right]
    if not A:core.append(left|right|{8})
    zones=[range(2,c),left,right]
    certs=[core,cuts(c),cuts(c+t)]
    def check(n,T):
        return not n or bool(T) and all(check(n-1,[row for row in T if x not in row]) for x in T[0])
    def table(Ws):
        return '[\n    '+',\n    '.join('('+form(w)+', '+form(nb(w))+')' for w in Ws)+']'
    f=f'''import Cert

/-!
Family {label}. Local vertices 0 and 1 are the portals. Vertices 2–4 are X,
5–7 are Y.{'' if A else ' Vertex 8 is z.'} The two roots are {c} and {c+t}.
Each root is followed by {q} singleton vertices and {len(labels)} pair vertices.
The offsets are independent of the numbering in the Python audit.
-/
namespace Linial
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rows{label} : List (List Nat) := [
    '''+',\n    '.join(form(xs) for xs in edges)+f''']

def block{label} : Block where
  m := {m}
  u := 0
  v := 1
  diff := by decide
  edge := fun x y => (rows{label}[x.val]?.getD []).contains y.val

namespace Family{label}
local notation "G" => block{label}

theorem sym : ∀ x y : Fin {m}, G.edge x y = true → G.edge y x = true := by
  decide +kernel

theorem irr : ∀ x : Fin {m}, G.edge x x = false := by decide +kernel

theorem degrees : ∀ x : Fin {m}, localDeg G x = 8{(' ∨ localDeg G x = 9' if A else '')} := by
  decide +kernel
'''
    for L,W,name,cost in zip(zones,certs,['center','left','right'],[2,q,q]):
        assert all(nb(w)<=set(L) for w in W)
        assert check(cost,[nb(w) for w in W])
        f+=f'''
def {name} : Zone G := {form(L)}
def {name}Cuts : Table G := {table(W)}

theorem {name}Cost (C : Fin {m} → Bool) (h : Here G C) : {cost} ≤ cnt {name} C :=
  cost G C h {name} {name}Cuts {cost} (by decide +kernel) (by decide +kernel)
'''
    f+=f'''
theorem low : LocalCost G {2+2*q} :=
  from_tables G center left right 2 {q} {q} (by decide +kernel) centerCost leftCost rightCost
'''
    for u,v,name in [(1,0,'one'),(0,1,'two'),(1,1,'both')]:
        picked={2,5 if A else 8}
        if u:picked.add(0)
        if v:picked.add(1)
        for r in roots:
            picked.update(range(r,r+q))
        f+=f'''
def {name}Set (x : Fin {m}) : Bool := {form(picked)}.contains x.val
theorem {name} : Choice G {2+2*q} {str(bool(u)).lower()} {str(bool(v)).lower()} {name}Set := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange {m}) index_mem G.edge {name}Set 2 3 sym
    (by decide +kernel) (by decide +kernel)
'''
    f+=f'''
theorem cert : Certified G {2+2*q} := by
  refine ⟨sym,irr,by decide,⟨2,by decide,by decide⟩,low,?_⟩
  intro p q h
  cases p <;> cases q
  · simp at h
  · exact ⟨_,two⟩
  · exact ⟨_,one⟩
  · exact ⟨_,both⟩

end Family{label}
end Linial
'''
    f=f.replace('local notation "G" => block'+label,'').replace(' G.',f' block{label}.')
    import re
    f=re.sub(r'\bG\b','block'+label,f)
    Path(f'Family{label}.lean').write_text(f,encoding='utf-8')
for a in [True,False]:generate(a)
