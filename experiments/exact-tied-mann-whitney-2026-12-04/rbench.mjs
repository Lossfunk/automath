import { WebR } from "webr";
import { readFileSync } from "node:fs";
const cases = JSON.parse(readFileSync("cases-fast.json"));
const r=new WebR();
await r.init();
console.log(await (await r.evalR("R.version.string")).toArray());
const arr=x=>"c("+x.join(",")+")";
try {
  for (const { k, trial, x, y, p, ms } of cases) {
    if (k>192) continue;
    const query=`local({x <- ${arr(x)}; y <- ${arr(y)}; f <- function() wilcox.test(x, y, exact=TRUE)$p.value; p <- f(); ts <- replicate(3L, unname(system.time(f(), gcFirst=FALSE)[[3]])); c(p, median(ts))})`;
    const [ref, secs]=await (await r.evalR(query)).toArray();
    if (Math.abs(ref-p)> 2e-11*Math.max(p,1e-160)) throw Error(JSON.stringify({k,trial,p,ref}));
    console.log(JSON.stringify({k,trial,p,ref,pythonMs:ms,webRMs:secs*1000}));
  }
} finally { await r.close(); }
