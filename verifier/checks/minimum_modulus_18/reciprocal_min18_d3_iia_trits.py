"""D3 Case IIa: keep all six trit pairs. Reuses the original front bounds."""
from reciprocal_min18_with20_prune import eval_fee
from reciprocal_min18_odd30_twenty_two import F,B_EXCESS,beta,price,TAIL_ERR
from itertools import permutations

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    for a,b in permutations(range(3),2):
        rows=[(18,0,0),(30,0,1),(42,0,2),(36,0,3),(20,1,0),(24,3,a),(40,7,0),(48,3,b)]
        fee=eval_fee(price,rows,max_2pow={36:2,48:8},max_3pow={36:3,18:3})
        L=1-(beta*B_EXCESS+TAIL_ERR+fee)/(1-beta)
        print(a,b,float(L))
        assert L>F('.71754')>F(361069,504000)
