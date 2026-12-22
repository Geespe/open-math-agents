#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){ printf("argc=%d\n",argc); for(int i=0;i<argc;i++) printf("argv[%d]=[%s]\n",i,argv[i]); if(argc>2){ ifstream f(argv[2]); printf("open=%d\n",(bool)f); string a,b; int k=0; while(f>>a>>b && k<3){ printf("%s %s\n",a.c_str(),b.c_str()); k++; } } return 0; }
