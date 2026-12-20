"""D with 28, 36 at A. Exclude 84 even."""
from reciprocal_min18_even30_with28 import core,lower,upper,F

def close_even84():
    fx=[(84,5,2)]
    loc={80:1,84:2,48:4,96:12}
    tr={36:0,72:0,84:1,96:1}
    dp={48:16,96:16}
    floors={18:F(1,5)}
    def bound(v,k,plus):
        lower(v,k,core+plus,loc,tr,even=(72,),depth=dp,floors=floors)
    bound('.72398','7.53',())
    for m in (45,56,105):upper(853,'.72398',m,fx)
    tr[45]=2
    loc[56]=3
    bound('.72766','7.44',(45,56))
    upper(844,'.72632',75,fx)
    upper(833,'.72005',80,fx)
    assert F('.72005')+F(1,80)-F('8.33')/1680<F('.72766')
    upper(833,'.73081',0,fx)
    tr.update({75:2,105:2})
    loc[80]=5
    dp[80]=8
    floors.update({15:F(1,7),20:F(1,21),40:F(1,21),36:F(1,7)})
    bound('.73110','7.33',(45,56,75,105))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    close_even84()
