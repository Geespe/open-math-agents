// Statistics are accumulated on dyadic ranges [K,2K). No prescribed roots.
#include <iomanip>
struct Group {
    I B=0,V=0,M=0,U=0,G=0,W=0,J=0;
    I Wtail=0,Jtail=0,pos=0,neg=0,endU=0,big=0,small=0;
    long double ledger=0., corrected=0., absolute=0., rate=0.;
    void print(I m, I K, I rootEnd, long double L) const {
        I D=K*(3*K-1);
        check(B-D==pos-neg,"deviation identity");
        std::cout<<m<<','<<K<<','<<rootEnd<<','<<D<<','<<M<<','<<U<<','<<B<<','<<V<<','
        <<neg<<','<<pos<<','<<(neg+pos+0.L)/D<<','<<V/(D+0.L)<<','
        <<absolute/D<<','<<ledger/D<<','<<corrected/D<<','<<G<<','<<W<<','<<J<<','
        <<Wtail<<','<<Jtail<<','<<endU<<','<<big<<','<<small<<','<<rate/D<<','<<L<<std::endl;
    }
};
void measure(I m, I end, const Labels& ref) {
    Stream input,output;
    I z=m*m;
    for(I K=1;K<end;K*=2){
        long double L=sqrtl(2*logl(K+0.L))/0.76422365358922066299L;
        Group a;
        for(I k=K;k<2*K;++k) {
            const I start=z;
            check(sq(root(z))==z,"start");
            I b=0,v=0,hits=0,un=0,pend=0,last=0,N=0,twoSeen=0;
            for(I i=1;i<=2*k;++i){
                I n=k*k+i, y=z;
                int c=input.at(n);
                check(2<=c&&c<=4,"square interior");
                for(;;){
                    int seen=output.at(++z);
                    twoSeen+=(seen==2);
                    if(seen==c)break;
                    if(seen==2){ ++un; ++pend; }
                }
                if(z<(I)ref.size())check(step(ref,y,n)==z,"short step");
                I w=z-y-1;
                if(c==2){
                    ++hits;b+=w;
                    a.G=std::max(a.G,i-last);a.W=std::max(a.W,w);
                    a.J=std::max(a.J,pend);
                    if(w>4*L)a.Wtail+=w;
                    if(pend>4)a.Jtail+=pend;
                    N+=pend;pend=0;last=i;
                }else{v+=w;check(w<=7,"binary step");}
            }
            a.J=std::max(a.J,pend);a.endU+=pend;
            if(pend>4)a.Jtail+=pend;
            check(N+pend==un && twoSeen==un+hits && un<=v,"unused decomposition");
            check(z-start==2*k+b+v,"length");
            a.M+=hits;a.U+=un;a.B+=b;a.V+=v;
            a.neg+=std::max<I>(2*k-b,0);a.pos+=std::max<I>(b-2*k,0);
            a.big+=b>2*k;a.small+=b<2*k;
            a.absolute+=L*std::abs(un-hits);
            a.ledger+=fabsl(b-2*k-L*(un-hits));
            a.corrected+=fabsl(b-2*k+v-L*(un-hits));
            a.rate+=fabsl(b+v-L*un);
            I y=z;
            z=sq(root(y)+1);
            if(z<(I)ref.size())check(step(ref,y,sq(k+1))==z,"square step");
        }
        a.print(m,K,root(z),L);
    }
}
int main(int argc,char**argv) {
    I end=argc>1?std::stoll(argv[1]):4096;
    check(2<=end && end<=65536 && (end&(end-1))==0,"power of 2");
    auto ref=dynamic_labels(100000);
    auto out=std::cout.rdbuf(std::cerr.rdbuf());
    small_tests(ref);
    std::cout.rdbuf(out);
    std::cout<<std::setprecision(11)<<"m,K,R_at_2K,D,M,U,B,V,neg,pos,L1_over_D,V_over_D,half_error,raw_residual,corrected_residual,max_g,max_w,max_j,W_above_4L,U_above_4,trailing_U,blocks_pos,blocks_neg,BU_residual,L\n";
    for(I m:{2,25,43}) measure(m,end,ref);
}
