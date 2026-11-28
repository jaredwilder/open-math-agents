#include <gmpxx.h>
#include <vector>
#include <algorithm>
#include <iostream>
#include <map>
#include <fstream>
#include <sstream>
#include <chrono>
using namespace std;
using Z=mpz_class; using V=vector<Z>;
const Z U=2188,C=2187,M=Z(1)<<262, cutoff=Z(1)<<100;
unsigned long long wins=0,over=0,under=0,reserves=0,branches=0,maxbits=0;
chrono::steady_clock::time_point start; int splitdepth=-1;
bool prime(const Z&p){ if(p<2)return false;for(int d:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}){if(p==d)return true;if(mpz_divisible_ui_p(p.get_mpz_t(),d))return false;} Z a,b=p-1;for(int base:{2,3,5}){Z q=base;mpz_powm(a.get_mpz_t(),q.get_mpz_t(),b.get_mpz_t(),p.get_mpz_t());if(a!=1)return false;}return true;}
V candidates(const V&opens,int budget,const Z&lo){V pr;Z d=1;for(int j=0;j<=budget&&d<=lo;j++,d*=3)pr.push_back(d);for(const Z&q:opens){auto n=pr.size();for(size_t i=0;i<n;i++){Z d=q*pr[i];if(d<=lo)pr.push_back(d);}}
V out;Z hi=2*lo-1;for(Z&d:pr){Z k=lo/d;mp_bitcnt_t b=mpz_sizeinbase(k.get_mpz_t(),2);Z p=(d<<b)-1;if(p>=lo&&p<hi&&prime(p))out.push_back(p);}sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return out;}
void printv(const V&v){for(auto &p:v)cout<<p<<",";}
bool visit(V &xs,V opens,int left,bool reserve,const Z&mod,Z lo,Z num,Z den,int depth=0){if(depth==splitdepth){cout<<"TASK "<<left<<" "<<reserve<<" "<<mod<<" "<<lo<<" "<<num<<" "<<den<<" "<<xs.size();for(auto &p:xs)cout<<" "<<p;cout<<" "<<opens.size();for(auto &p:opens)cout<<" "<<p;cout<<endl;return false;}while(true){wins++;maxbits=max(maxbits,(unsigned long long)mpz_sizeinbase(lo.get_mpz_t(),2));if(wins%1000000==0)cerr<<"windows="<<wins<<" maxbits="<<maxbits<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
if(U*num>=2*C*den){over++;return false;}
int k=opens.size()+left;
if(reserve&&left==0){reserves++;return false;}
if(reserve&&lo>=5){Z x=lo+1,y=lo-1,a,b,rootfloor=lo>mod?lo:mod+1;mpz_pow_ui(a.get_mpz_t(),x.get_mpz_t(),k);mpz_pow_ui(b.get_mpz_t(),y.get_mpz_t(),k-1);if((M+1)*U*num*a*(rootfloor+1) < M*2*C*den*b*(lo-3)*rootfloor){under++;return false;}}
if(lo>=5){Z x=lo+1,y=lo-1,a,b;mpz_pow_ui(a.get_mpz_t(),x.get_mpz_t(),k+1);mpz_pow_ui(b.get_mpz_t(),y.get_mpz_t(),k);if((M+1)*U*num*a < M*2*C*den*b*(lo-3)){under++;return false;}}
if(reserve&&left==0){reserves++;return false;}
if(lo>cutoff){cout<<"UNRESOLVED left="<<left<<" lo="<<lo<<" reserve="<<reserve<<" support=";printv(xs);cout<<" opens=";printv(opens);cout<<endl;return true;}
for(const Z &p:candidates(opens,left,lo)){if(p==3||find(xs.begin(),xs.end(),p)!=xs.end())continue;int j=0;Z z=p+1;while(mpz_divisible_ui_p(z.get_mpz_t(),3)){z/=3;j++;}V nxt;Z pp=p+1;for(const Z&q:opens)if(!mpz_divisible_p(pp.get_mpz_t(),q.get_mpz_t()))nxt.push_back(q);bool eligible=reserve&&p%3==2&&p%mod==1;xs.push_back(p);branches++;
if(eligible&&visit(xs,nxt,left-j,false,mod,p+1,num*pp,den*p,depth+1))return true;
if(!(reserve&&j==left)){nxt.push_back(p);if(visit(xs,nxt,left-j,reserve,mod,p+1,num*pp,den*p,depth+1))return true;}
xs.pop_back();}
lo=2*lo-1;}}
int main(int argc,char**argv){string mode=argc>1?argv[1]:"odd";if(mode=="task"){string tag;int left,rs,nx,no;Z mod,lo,num,den;cin>>tag>>left>>rs>>mod>>lo>>num>>den>>nx;V xs(nx);for(auto &p:xs)cin>>p;cin>>no;V opens(no);for(auto &p:opens)cin>>p;start=chrono::steady_clock::now();if(argc>2)splitdepth=atoi(argv[2]);bool result=visit(xs,opens,left,rs,mod,lo,num,den);cout<<"RESULT windows="<<wins<<" over="<<over<<" under="<<under<<" reserve="<<reserves<<" branches="<<branches<<" maxbits="<<maxbits<<" unresolved="<<result<<endl;return result;}if(argc>2)splitdepth=atoi(argv[2]);V xs={Z(23),Z(137),Z(547)};int left=5;Z mod=0;
if(mode=="odd")left--;else if(mode=="2mod4"){xs.push_back(5);left--;}else if(mode=="4mod8"){xs.push_back(17);left-=2;}else if(mode=="8mod16"){xs.push_back(257);xs.push_back(43);xs.push_back(11);left-=2;}else if(mode=="high")mod=Z(1)<<21;else return 2;
Z n=1,d=1;for(Z&p:xs){n*=p+1;d*=p;}start=chrono::steady_clock::now();bool unresolved=visit(xs,{},left,mod!=0,mod,3,n,d);cout<<"mode="<<mode<<" windows="<<wins<<" over="<<over<<" under="<<under<<" reserve="<<reserves<<" branches="<<branches<<" maxbits="<<maxbits<<" unresolved="<<unresolved<<endl;return unresolved;}
