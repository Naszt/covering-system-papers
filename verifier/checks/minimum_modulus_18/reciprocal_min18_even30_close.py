"""D, 36 at A and 84 odd. Use the mod-9 or mod-27 breakpoint."""
from reciprocal_min18_even30_with28 import core,lower,upper,F
fix=[(84,5,3),(80,2,1)]
first=(56,105,108,120)
more=(112,144,162,168,180,192,210,216)
last=core+first+(45,75)+more
loc={84:3,56:3,80:1,100:1,112:3}
tr={36:0,96:1,45:2,75:2,105:2,162:0}
even=(72,96,108,144,162,192)
floors={18:F(1,5)}
with5={**floors,15:F(1,7),20:F(1,21)}
full={**with5,40:F(1,21)}

def stage():
    lower('.72202','7.53',core,{80:1,84:3},{36:0,96:1},even=(72,96),floors=floors)
    for m in first:upper(853,'.72202',m,fix)
    for h in (0,2):upper(875,'.71883',fix=[(100,2,h)])
    lower('.72375','7.49',core+first,loc,tr,even=even,floors=floors)
    upper(849,'.72353',45,fix)
    lower('.72520','7.38',core+first+(45,),loc,tr,even=even,floors=floors)
    upper(833,'.72673',75,fix)
    for m,i,u,L in [(80,2,'.71598',1680),(100,2,'.71790',2100),(112,4,'.72115',0)]:
        upper(833,u,75,[(84,5,3),(m,i,-1)])
        if L:assert F(u)+F(1,m)-F('8.33')/L<F('.72520')
    lower('.72680','7.33',core+first+(45,112),{**loc,80:5},tr,even=even,depth={80:8},
          floors={**floors,20:F(1,21),40:F(1,21)})
    lower('.72716','7.33',core+first+(45,75),loc,tr,even=even,floors=with5)
    for m in more:upper(833,'.72716',m,fix)
    lower('.72779','7.33',last,loc,tr,even=even,floors=with5)
    upper(833,'.72005',80,[(84,5,3)])
    assert F('.72005')+F(1,80)-F('8.33')/1680<F('.72779')
    upper(833,'.73081',fix=fix)
    upper(833,'.72772',fix=fix,filled=2)

def close():
    final={**loc,80:5}
    for m,v in [(48,'.73127'),(72,'.73092')]:
        lower(v,'7.33',last,{**final,m:2},{**tr,m:1},even=even,depth={80:8},floors=full)
    lower('.73140','7.33',last,{**final,48:4,108:2},{**tr,72:0,108:1},even=even,depth={80:8,48:16},floors=full)
    lower('.72821','7.33',last,final,tr,even=even,depth={80:8},floors=full)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    stage()
    close()
