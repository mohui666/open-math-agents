// Exact decimal suffix certificate for four nonzero exponent digits.
// Build with a C++17 compiler and GMP. Optional arguments choose a row shard.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Z = mpz_class;
constexpr int width = 320, precision = 680, weight = 5;
std::array<Z,precision+1> ten;
std::array<std::array<Z,10>,precision> factor;
std::array<Z,precision> slope, shortMod;
std::array<int,92> cutoff{};
std::array<std::uint64_t,weight+1> stableCount{}, counts{};
std::array<int,weight+1> stableMax{};
std::array<std::pair<int,int>,weight> path{};
std::uint64_t fallback=0, smallBlock=0;
int shard=0, shards=1;
bool directProducts=false;

int firstFive(const Z &x) {
    char buf[2*precision+16];
    mpz_get_str(buf,10,x.get_mpz_t());
    auto len=std::char_traits<char>::length(buf);
    for (std::size_t i=0;i<len;++i) if (buf[len-1-i]=='5') return static_cast<int>(i);
    return -1;
}

[[noreturn]] void fail(const std::string &msg) {
    for (auto [a,j]:path) std::cerr << ' ' << a << "*10^" << j;
    throw std::runtime_error(msg);
}

// Once a new position exceeds the existing witness, every higher addition
// preserves it. Consequently only the positions reached below require tests.
void stableTree(const Z &x,const Z &step,int j,int depth,int cap,int &furthest) {
    int p=firstFive(x);
    if (p<0) fail("increase stable precision");
    ++stableCount[depth];
    stableMax[depth]=std::max(stableMax[depth],p);
    furthest=std::max(furthest,p);
    if (depth==cap) return;
    for (int g=j+1;g<=p;++g) {
        Z increment=step*ten[g]%ten[width], child=x;
        for (int b=1;b<=9;++b) {
            child+=increment;
            if (child>=ten[width]) child-=ten[width];
            stableTree(child,step,g,depth+1,cap,furthest);
        }
    }
}

void setup(bool readBounds) {
    ten[0]=1;
    for (int j=1;j<=precision;++j) ten[j]=ten[j-1]*10;
    if (2*width+3>precision) fail("insufficient precision for coefficient");
    factor[0][1]=3;
    for (int j=0;j<precision;++j) {
        if (j>0) mpz_powm_ui(factor[j][1].get_mpz_t(),factor[j-1][1].get_mpz_t(),10,ten[precision].get_mpz_t());
        factor[j][0]=1;
        for (int a=2;a<=9;++a) factor[j][a]=factor[j][a-1]*factor[j][1]%ten[precision];
        if (j>=2) {
            if (factor[j][1]%ten[j+1]!=1) fail("period identity failed");
            shortMod[j]=ten[std::min({72,j+1,precision-j-1})];
            slope[j]=(factor[j][1]/ten[j+1])%shortMod[j];
        }
    }
    if(readBounds) {
        for(auto &x:cutoff) if(!(std::cin>>x) || x<2 || x>=precision) fail("invalid cutoff");
        return;
    }
    const int start=width+2;
    Z c=factor[start][1]/ten[start+1]%ten[width];
    Z rPower=1;
    for (int r=0;r<=91;++r) {
        int furthest=-1;
        int seen=firstFive(rPower);
        if(seen>=0){cutoff[r]=std::max(2,seen);rPower*=3;continue;}
        int occupied=(r%10!=0)+(r/10!=0);
        Z step=rPower*c%ten[width];
        for (int a=1;a<=9;++a) {
            Z x=a*step%ten[width];
            stableTree(x,step,0,1,weight-occupied,furthest);
        }
        cutoff[r]=std::max(furthest+3,static_cast<int>(rPower.get_str().size()));
        rPower*=3;
    }
    std::cout << "stable maxima:";
    for (int i=1;i<=weight;++i) std::cout << " " << stableMax[i];
    std::cout << "; root cutoff " << cutoff[0] << std::endl;
}

void leaves(const Z &y,int j,int depth) {
    // For D=10^(j+1), F=1+D*s; (y*F^a)/D is y/D+a*y*s
    // modulo any power of ten dividing D. Precision is capped before division.
    bool affine=j>=2 && !directProducts;
    Z high,change;
    if (affine) {
        high=(y/ten[j+1])%shortMod[j];
        change=(y%shortMod[j])*slope[j]%shortMod[j];
    }
    for (int a=1;a<=9;++a) {
        ++counts[depth];
        if (affine) {
            high+=change;
            if (high>=shortMod[j]) high-=shortMod[j];
            if (firstFive(high)>=0) {++smallBlock;continue;}
        }
        ++fallback;
        Z full=y*factor[j][a]%ten[precision];
        if (firstFive(full)<0) {
            path[depth-1]={a,j}; fail("terminal exponent needs more precision");
        }
    }
}

void bounded(const Z &y,int small,int last,int depth) {
    if (depth==weight) return;
    int p=firstFive(y);
    if (p<0 && small>91) fail("intermediate exponent needs more precision");
    int limit=p<0 ? cutoff.at(small) : std::max(2,p);
    if (small<=91) limit=std::min(limit,cutoff.at(small));
    if (limit>precision-1) fail("precision exhausted");
    for (int j=last+1;j<limit;++j) {
        if (depth==0 && j%shards!=shard) continue;
        if (depth==weight-1) {leaves(y,j,weight);continue;}
        for (int a=1;a<=9;++a) {
            path[depth]={a,j};
            ++counts[depth+1];
            int nextSmall=(small>91 || j>=2) ? 92 : std::min(92,small+a*(j==0?1:10));
            Z next=y*factor[j][a]%ten[precision];
            bounded(next,nextSmall,j,depth+1);
        }
        if (depth==0 && j%(10*shards)<shards)
            std::cout << "shard " << shard << " first-position " << j << " terminal " << counts[weight] << std::endl;
    }
}

int main(int argc,char **argv) {
    if(argc==2 && std::string(argv[1])=="--bounds"){
        setup(false);
        for(auto v:cutoff)std::cout<<v<<" ";
        std::cout<<std::endl;return 0;
    }
    if (argc!=1 && argc!=3 && argc!=4) return 2;
    if (argc>=3) {shard=std::stoi(argv[1]);shards=std::stoi(argv[2]);}
    if (argc==4) {
        if (std::string(argv[3])!="--bounds-stdin") return 2;
    }
    if (shards<=0 || shard<0 || shard>=shards) return 2;
    setup(argc==4);
    bounded(1,0,-1,0);
    std::cout << "PASS shard "<<shard<<"/"<<shards<<" weights";
    for (int i=1;i<=weight;++i) std::cout<<" "<<counts[i];
    std::cout<<" affine "<<smallBlock<<" full "<<fallback<<std::endl;
}
