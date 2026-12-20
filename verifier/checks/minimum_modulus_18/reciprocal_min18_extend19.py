"""Eleven original plans recalibrated to the extended prefix tail."""
from reciprocal_min18_joint14_tail import main,F
from reciprocal_min18_tail import plans,beta

def consequences(fee,err,t):
    s=(1-beta-fee+2*err)/beta
    assert 0<s<1/F('8.95')
    assert F('.030933078776')<s*(1-F('.71018'))-(err+t)/beta
    for v,target in [(F(11,15),'1.02834886'),(F(20287,28800),'1.03157758')]:
        assert 1+s*(1-v)-(err+t)/beta>F(target)
        print(v,float(1+s*(1-v)-(err+t)/beta))

if __name__=='__main__':
    consequences(*main(plans,beta,F('.001128370')))
