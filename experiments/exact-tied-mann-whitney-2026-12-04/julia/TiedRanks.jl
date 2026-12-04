module TiedRanks
export input, dense, grouped, probability

# Doubled midranks are integers. Shift and divide by common gcd without
# changing a conditional, fixed-size rank sum comparison.
function input(ranks::Vector{Float64}, nx::Int)
    n=length(ranks)
    0<nx<n || throw(ArgumentError("nonempty groups required"))
    doubled=Int.(2 .* ranks)
    lo=minimum(doubled)
    g=foldl(gcd,(w-lo for w in doubled);init=0)
    g=max(g,1)
    norm=(doubled .- lo) .÷ g
    swap=nx>n-nx
    selected=swap ? ((nx+1):n) : (1:nx)
    s=sum(@view norm[selected])
    pool=sort(norm)
    blocks=Tuple{Int,Int}[]
    i=1
    while i<=n
        j=searchsortedlast(pool,pool[i])
        push!(blocks,(pool[i],j-i+1))
        i=j+1
    end
    (;blocks,pool,k=length(selected),s,swap)
end

# Strong dense control: same normalized ranks; reachable lower and upper sum
# bounds; in-place descending cardinality; both tails in one pass.
# Observations <= 1023 ensure every partial count lies below Float64 overflow;
# Float64 is still rounded, not exact rational arithmetic.
function dense(z; cap=55_000_000)
    pool=z.pool
    n=length(pool); k=z.k; obs=z.s
    n<=1023 || throw(ArgumentError("floating reference count limit"))
    width=1+sum(@view pool[n-k+1:n])
    width*(k+1)<=cap || throw(ArgumentError("dense reference table cap"))
    dp=zeros(Float64,width,k+1)
    dp[1,1]=1
    high=zeros(Int,k+1)
    low=[0;cumsum(@view pool[1:k])]
    for (i,w) in enumerate(pool)
        for j in min(i,k):-1:max(1,k-(n-i))
            @inbounds @simd for v in low[j]:high[j]
                dp[1+v+w,j+1]+=dp[1+v,j]
            end
            high[j+1]=high[j]+w
        end
    end
    row=@view dp[:,k+1]
    nall=sum(row)
    lo=sum(@view row[1:obs+1])/nall
    hi=sum(@view row[obs+1:end])/nall
    z.swap ? (hi,lo) : (lo,hi)
end

function group_tail(z, ::Type{T}; finish=2, statecap=2_000_000) where {T<:Integer}
    bs=sort(z.blocks;by=last)
    n=length(z.pool); k=z.k; obs=z.s
    finish in (1,2) || throw(ArgumentError("expected one or two final blocks"))
    if length(bs)==1
        q=T(binomial(big(n),k))
        return (q,q,q)
    end
    nfinish=min(finish,length(bs))
    table=Dict{Tuple{Int,Int},T}((0,0)=>one(T))
    remaining=n
    for (w,m) in @view bs[1:end-nfinish]
        remaining-=m
        ways=[T(binomial(big(m),j)) for j in 0:min(m,k)]
        dest=Dict{Tuple{Int,Int},T}()
        for ((a,s),c) in table
            for j in max(0,k-a-remaining):min(m,k-a)
                key=(a+j,s+j*w)
                dest[key]=get(dest,key,zero(T))+c*ways[j+1]
                length(dest)>statecap && throw(ArgumentError("grouped state cap exceeded"))
            end
        end
        table=dest
    end
    lo=hi=tot=zero(T)
    if nfinish==1
        w,m=last(bs)
        ways=[T(binomial(big(m),j)) for j in 0:min(m,k)]
        for ((used,s),c) in table
            t=k-used
            count=c*ways[t+1]
            value=s+t*w
            value<=obs && (lo+=count)
            value>=obs && (hi+=count)
            tot+=count
        end
    else
        (a,m),(b,l)=minmax(bs[end-1],bs[end])
        A=[T(binomial(big(m),j)) for j in 0:min(m,k)]
        B=[T(binomial(big(l),j)) for j in 0:min(l,k)]
        pref=Dict{Int,Tuple{Int,Vector{T}}}()
        for ((used,s),c) in table
            t=k-used
            first,cs=get!(pref,t) do
                first=max(0,t-l)
                value=T[0]
                for j in first:min(m,t)
                    push!(value,value[end]+A[j+1]*B[t-j+1])
                end
                (first,value)
            end
            delta=s+t*b-obs
            i=1+clamp(cld(delta,b-a)-first,0,length(cs)-1)
            j=1+clamp(fld(delta,b-a)+1-first,0,length(cs)-1)
            lo+=c*(cs[end]-cs[i])
            hi+=c*cs[j]
            tot+=c*cs[end]
        end
    end
    @assert tot==binomial(big(n),k)
    z.swap ? (hi,lo,tot) : (lo,hi,tot)
end

# Each intermediate term counts distinct subsets of n items, so n<128
# is a conservative sufficient bound for UInt128.
grouped(z;kw...)=length(z.pool)<128 ? group_tail(z,UInt128;kw...) : group_tail(z,BigInt;kw...)
function probability(v::Tuple{T,T,T},tail::Symbol=:both) where {T<:Integer}
    lo,hi,tot=v
    tail==:left && return big(lo)//big(tot)
    tail==:right && return big(hi)//big(tot)
    tail==:both || throw(ArgumentError("expected :both, :left, or :right"))
    min(big(tot),2*min(big(lo),big(hi)))//big(tot)
end
end
