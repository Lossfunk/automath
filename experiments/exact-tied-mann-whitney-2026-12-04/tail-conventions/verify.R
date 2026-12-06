stopifnot(getRversion() >= "4.6.0")
cat(R.version.string, "\n")
cat("coin", as.character(packageVersion("coin")), "\n")
check <- function(x, y, doubled, centered) {
    d <- data.frame(value=c(x,y),group=factor(rep(c("x","y"),c(length(x),length(y)))))
    cp <- function(a) coin::pvalue(coin::wilcox_test(value ~ group, data=d,
        distribution="exact", alternative=a))
    rr <- wilcox.test(x,y,exact=TRUE)$p.value
    cc <- cp("two.sided")
    matched <- min(1,2*min(cp("less"), cp("greater")))
    stopifnot(abs(rr-doubled)<1e-12,abs(cc-centered)<1e-12,abs(rr-matched)<1e-12)
    cat(sprintf("%d:%d  base R %.15g  coin %.15g  coin matched %.15g\n",length(x),length(y),rr,cc,matched))
}
check(c(5,5,5,6,4), c(6,6,7,7,6,5), 34/462, 21/462)
check(c(5,5,7,4,5,5,5,4), c(5,5,6,5,6,6,6,5,6,6,7,5), 5022/125970, 6568/125970)
check(c(5,5,5,6,4), c(6,6,7,7,6), 8/252, 8/252)
