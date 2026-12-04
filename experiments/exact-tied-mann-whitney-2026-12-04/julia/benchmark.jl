using HypothesisTests
using Statistics, Random
include("JuliaStatsAdapter.jl")
using .JuliaStatsAdapter: exact_pvalue
using .JuliaStatsAdapter.TiedRanks

const Tails=(:left,:right,:both)
asinput(t)=input(t.ranks,t.nx)
groute(x,y;finish=2)=finish==2 ? exact_pvalue(ExactMannWhitneyUTest(x,y)) : probability(grouped(asinput(ExactMannWhitneyUTest(x,y));finish))
function droute(x,y)
    t=ExactMannWhitneyUTest(x,y)
    lo,hi=dense(asinput(t))
    min(1,2*min(lo,hi))
end
approx_equal(a,b)=isapprox(Float64(a),Float64(b);atol=0,rtol=2e-12)

function compositions(k)
    [[fill(0,i);fill(1,j);fill(2,k-i-j)] for i in 0:k for j in 0:k-i]
end

function verify_small()
    total=0
    for n in 2:9, k in 1:n-1, x in compositions(k), y in compositions(n-k)
        t=ExactMannWhitneyUTest(x,y)
        z=asinput(t)
        q=grouped(z)
        @assert q==grouped(z;finish=1)
        d=dense(z)
        @assert approx_equal(d[1],probability(q,:left))
        @assert approx_equal(d[2],probability(q,:right))
        for tail in Tails
            @assert approx_equal(pvalue(t;tail),exact_pvalue(t;tail))
            @assert exact_pvalue(t;tail)==probability(q,tail)
        end
        total+=1
    end
    println("small_all_three_tails=",total)
end

function medtime(f,reps)
    f()
    ts=Float64[]
    for _ in 1:reps
        GC.gc(false)
        t=time_ns()
        f()
        push!(ts,(time_ns()-t)/1e6)
    end
    median(ts)
end

function cap_fixture()
    x=repeat([3,4,5,5,6,6,7,7,8],2)[1:17]
    y=repeat([4,5,5,6,6,7,7,8,9],2)[1:17]
    t=ExactMannWhitneyUTest(x,y)
    @assert binomial(big(34),17)>2^30
    @assert t.tie_adjustment>0
    caught=false
    try
        pvalue(t)
    catch ex
        ex isa HypothesisTests.ComputationTooLarge || rethrow()
        caught=true
        println("stock_refusal=",sprint(showerror,ex))
    end
    @assert caught
    q=groute(x,y)
    @assert approx_equal(q,droute(x,y))
    println("cap_fixture_exact=",q," decimal=",Float64(q))
end

function compare(x,y,k,trial)
    q=groute(x,y)
    z=asinput(ExactMannWhitneyUTest(x,y))
    @assert approx_equal(q,droute(x,y))
    levels=length(z.blocks)
    onems="-"
    if k in (32,64,96,128) && trial!="untied" && trial!="pixel"
        @assert q==groute(x,y;finish=1)
        onems=string(medtime(()->groute(x,y;finish=1),3))
    end
    groupedms=medtime(()->groute(x,y),5)
    densems=medtime(()->droute(x,y),5)
    println(join((k,trial,levels,Float64(q),densems,onems,groupedms), '\t'))
    flush(stdout)
end

println("Julia ",VERSION," / HypothesisTests ",pkgversion(HypothesisTests)," / threads=",Threads.nthreads())
verify_small()
cap_fixture()
println("per_group\tcase\tlevels\tp\tdense_ms\tone_block_ms\ttwo_block_ms")
for line in eachline("wine.tsv")
    k,t,x,y=split(line,'\t')
    compare(parse.(Int,split(x,',')),parse.(Int,split(y,',')),parse(Int,k),t)
end
rng=MersenneTwister(20261204)
raw=randperm(rng,64)
compare(raw[1:32],raw[33:64],32,"untied")
if isfile("pixels.tsv")
    for line in eachline("pixels.tsv")
        k,t,x,y=split(line,'\t')
        compare(parse.(Int,split(x,',')),parse.(Int,split(y,',')),parse(Int,k),t)
    end
end
