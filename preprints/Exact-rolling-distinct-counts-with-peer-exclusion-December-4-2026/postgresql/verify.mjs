const { PGlite } = await import(process.argv[2] ?? '@electric-sql/pglite');
import fs from 'node:fs/promises';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
const hash = (b) => createHash('sha256').update(b).digest('hex');
const pg = new PGlite();
await pg.waitReady;
const version=(await pg.query('SELECT version()')).rows[0].version;
console.log(version);
await pg.exec('CREATE TABLE loaded(rid BIGINT,t INTEGER,k INTEGER,e INTEGER)');
const input = await fs.readFile('day.csv');
await pg.query("COPY loaded FROM '/dev/blob' CSV",[],{blob:new Blob([input])});
await pg.exec('CREATE TABLE src AS SELECT rid,t,NULLIF(k,-1) AS k,e<>0 AS eligible FROM loaded');
const stored=JSON.parse(await fs.readFile('timings.json','utf8'));
let noDistinct = false;
try {
 await pg.query('SELECT COUNT(DISTINCT k) OVER (ORDER BY t RANGE BETWEEN 15 PRECEDING AND 15 FOLLOWING EXCLUDE GROUP) FROM src LIMIT 1');
} catch(e) {
 noDistinct = e.code==='0A000' && e.message.includes('DISTINCT');
 console.log('Stock feature check:', e.code, e.message);
}
if(!noDistinct) throw Error('Expected documented DISTINCT window limitation');
for (const L of [15,60]) for (const mode of ['GROUP','TIES']) {
 let text = L===60&&mode==='GROUP'? await fs.readFile('example.sql','utf8'):
   await fs.readFile(`query-${L}-${mode}.sql`,'utf8');
 text=text.trim().replace(/;$/,'');
 const ans=(await pg.query(`SELECT rid,c FROM (${text}) AS q ORDER BY rid`)).rows;
 const out=Buffer.alloc(4*ans.length);
 for(let j=0;j<ans.length;j++) {
   if(Number(ans[j].rid)!==j)throw Error('Unexpected row identity');
   out.writeInt32LE(Number(ans[j].c),4*j);
 }
 const ref=execFileSync('./native',['day.csv',String(L),String(L),'0',mode==='TIES'?'1':'0'],
   {maxBuffer:2000000,stdio:['ignore','pipe','ignore']});
 if(!out.equals(ref)) throw Error(`Native mismatch at ${L} ${mode}`);
 const sha=hash(out);
 if(L===15 && stored.cases.find(x=>x.L===15&&x.mode===mode).digest!==sha)
   throw Error('Cross engine hash mismatch');
 console.log(JSON.stringify({L,mode,rows:ans.length,sha,unchangedExample:L===60&&mode==='GROUP',
   comparison:L===15?'native vector and DuckDB digest':'native vector'}));
}
await pg.close();
