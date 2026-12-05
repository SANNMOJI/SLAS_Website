(function(){
"use strict";
const W=100,H=66,CS=0.12,PX=6;
const BW=0.72, BH=0.52, V0=0.5;
let CAP=0.10;
const CAPH=BH*0.95;  // 1セルに積む雪の高さの上限(ブレード高さ未満に保つので赤い山はできない)
const KG=300;       // 雪の密度[kg/m³](100L=約30kg)
const CLR=4.5;       // 車体(72cm角)が向きを変えても当たらない余裕[セル]
const TURNB=5;      // 大きく曲がる地点に求める障害物からの距離[セル]
const MG=0.05;      // レーンの両脇に確保する余裕[m]
const SOFT=7;
const BM=1.4;
const KS=140;        // 通過する雪1m³あたりの経路コスト係数(積載率が高いほど効く)
const SPILL=0.012;
const MAXRE=40;
const BACK=0.6;     // 後退距離[m]
const FAILMAX=80;   // 後退の上限回数(超えたら停止)
const T=new Uint8Array(W*H);
const IN=new Uint8Array(W*H);
const WORK=new Uint8Array(W*H);
const BAD=new Uint8Array(W*H);            // 境界から出そうになった地点(値が大きいほど避ける)
const snow=new Float32Array(W*H);
const cv=document.getElementById('cv'),ctx=cv.getContext('2d');
let tool=4,R,running=false,last=0,total0=0,zone0=1,B=null,BO=null;
let BP=[],closed=false,HOME=null,hd=false;
let mapWorkCells=[],simWorkMapIds=new Int32Array(W*H).fill(-1),mapProgressSignature=null;
let forecastBaseSeconds=null;
// IDから画面上の要素を取得します。
const $=id=>document.getElementById(id);
// グリッド座標を配列位置に変換し、座標が範囲内か判定します。
const idx=(c,r)=>r*W+c, inb=(c,r)=>c>=0&&r>=0&&c<W&&r<H;
// 設定された積雪深をもとにセルの雪量を決めます。
const rnd=()=>{const d=$('depth').value/100;return d*(0.7+Math.random()*0.6)};
// 機体の座標をグリッド上のセル位置に変換します。
const cellOf=p=>idx(Math.min(W-1,Math.max(0,Math.floor(p.x/CS))),Math.min(H-1,Math.max(0,Math.floor(p.y/CS))));

// 指定範囲のセルをまとめて塗ります。
function rect(c0,r0,w,h,v){for(let r=r0;r<r0+h;r++)for(let c=c0;c<c0+w;c++)if(inb(c,r))set(c,r,v)}
// セルの地形と雪量を更新します。
function set(c,r,v){const i=idx(c,r);T[i]=v;WORK[i]=v===1?1:0;snow[i]=(v===1)?rnd():0}
// デモ用の初期マップを作成します。
function sample(){T.fill(0);WORK.fill(0);snow.fill(0);
 rect(10,20,66,22,1);rect(10,6,16,14,1);
 rect(79,38,18,24,2);
 rect(50,26,12,9,3);rect(30,32,3,3,3);
 BP=[{x:.5,y:.5},{x:11.7,y:.5},{x:11.7,y:7.7},{x:6,y:7.7},{x:.5,y:5.9}];closed=true;buildIN();
 B=null;reset()}
// マップを保ったまま走行状態と統計を初期化します。
function reset(){
 B=null;BAD.fill(0);setHome();hd=false;
 for(let i=0;i<T.length;i++)snow[i]=(T[i]===1)?(snow[i]>0?snow[i]:rnd()):0;
 const hx=HOME?HOME.x:1,hy=HOME?HOME.y:1;
 R={x:hx,y:hy,th:0,load:0,queue:[],segs:[],plan:[],cur:null,resume:null,needDump:false,phase:'work',home:false,done:false,err:false,t:0,dist:0,trips:0,started:false,spill:0,replans:0,hist:[{x:hx,y:hy,th:0}],back:0,fails:0,failMode:''};
 running=false;$('run').textContent='▶ 走行開始';
 forecastBaseSeconds=null;
 countZone();
 msg('');stats();draw()}
// 除雪対象エリアの雪量とセル数を集計します。
function countZone(){total0=0;zone0=0;for(let i=0;i<T.length;i++)if(WORK[i]&&T[i]===1&&IN[i]){total0+=snow[i];zone0++}}
// 画面の案内メッセージを更新します。
function msg(s){$('msg').textContent=s}
function syncMapProgress(){
 if(typeof window.updateSnowMapProgress!=='function')return;
 const total=new Uint16Array(mapWorkCells.length),remaining=new Uint16Array(mapWorkCells.length);
 for(let i=0;i<simWorkMapIds.length;i++){
  const id=simWorkMapIds[i];
  if(id<0||!WORK[i]||T[i]!==1||!IN[i])continue;
  total[id]++;
  if(snow[i]>0.004)remaining[id]++;
 }
 const cleared=[];
 for(let id=0;id<total.length;id++)if(total[id]>0&&remaining[id]===0)cleared.push(id);
 const signature=cleared.join(',');
 if(signature===mapProgressSignature)return;
 mapProgressSignature=signature;
 window.updateSnowMapProgress(cleared.map(id=>mapWorkCells[id]));
}
function estimateWorkMinutes(){
 if(!zone0)return '除雪範囲を指定';
 if(forecastBaseSeconds===null){
  const lanes=plan();
  if(!lanes.length)return '走行経路を計画できません';
  const dumpCells=[];
  for(let i=0;i<T.length;i++)if(T[i]===2&&IN[i])dumpCells.push({x:i%W+.5,y:((i/W)|0)+.5});
  if(!dumpCells.length)return '雪置き場を指定';
  let distance=0,weightedDumpDistance=0,weight=0,x=R.x/CS,y=R.y/CS;
  for(const lane of lanes){
   const length=Math.abs(lane.ex-lane.sx);
   distance+=Math.hypot(lane.sx/CS-x,lane.y/CS-y)+length;
   x=lane.ex/CS;y=lane.y/CS;
   let nearest=Infinity;
   for(const dump of dumpCells)nearest=Math.min(nearest,Math.hypot((lane.sx+lane.ex)/(2*CS)-dump.x,lane.y/CS-dump.y)*CS);
   weightedDumpDistance+=nearest*Math.max(length,CS);
   weight+=Math.max(length,CS);
  }
  if(HOME)distance+=Math.hypot(HOME.x/CS-x,HOME.y/CS-y)*CS;
  const volume=total0*CS*CS;
  const trips=Math.ceil(volume/(CAP*0.94));
  const averageDumpDistance=weightedDumpDistance/weight;
  forecastBaseSeconds=(distance+trips*averageDumpDistance*2)/V0+volume/0.05;
  forecastBaseSeconds*=1.25;
 }
 const speed=Math.max(1,Number($('spd').value));
 return '約 '+Math.max(1,Math.ceil(forecastBaseSeconds/speed/60))+' 分';
}

// 地図上の除雪範囲と雪置き場をシミュレーション用グリッドへ反映します。
function setMapPaint(areas){
 if(R.started){msgLock();return false}
 const keys=['work','dump'];
 if(!areas||keys.some(k=>!Array.isArray(areas[k]))){
  msg('地図の塗り分けデータを読み取れませんでした。');return false}
 let minRow=Infinity,maxRow=-Infinity,minCol=Infinity,maxCol=-Infinity;
 let count=0;
 for(const key of keys)for(const point of areas[key]){
  if(!Array.isArray(point)||!Number.isInteger(point[0])||!Number.isInteger(point[1])){
   msg('地図の塗り分けデータを読み取れませんでした。');return false}
  minRow=Math.min(minRow,point[0]);maxRow=Math.max(maxRow,point[0]);
  minCol=Math.min(minCol,point[1]);maxCol=Math.max(maxCol,point[1]);
  count++;
 }
 if(!count){
  window.snowMapDemoTransform=null;
  mapWorkCells=[];simWorkMapIds.fill(-1);mapProgressSignature=null;
  T.fill(0);WORK.fill(0);snow.fill(0);
  BP=[{x:.2,y:.2},{x:11.8,y:.2},{x:11.8,y:7.72},{x:.2,y:7.72}];
  closed=true;buildIN();B=null;reset();msg('地図上に除雪範囲がありません。');return true;
 }
 const scale=Math.max(0.8,Math.min(63/(maxCol-minCol+1),46/(maxRow-minRow+1)));
 const midRow=(minRow+maxRow)/2,midCol=(minCol+maxCol)/2;
 window.snowMapDemoTransform={midRow,midCol,scale,originX:42,originY:31,cellSize:CS};
 const nextT=new Uint8Array(W*H),nextWork=new Uint8Array(W*H),nextSnow=new Float32Array(W*H);
 const nextMapWorkIds=new Int32Array(W*H).fill(-1);
 const nextMapWorkCells=areas.work.map(([row,col])=>[row,col]);
 const mapWorkIds=new Map(nextMapWorkCells.map(([row,col],id)=>[row+':'+col,id]));
 const apply=(source,type)=>{
  for(const [row,col] of source){
   const x=42+(col-midCol)*scale,y=31-(row-midRow)*scale,half=scale/2;
   const c0=Math.max(0,Math.ceil(x-half-.5)),c1=Math.min(W-1,Math.floor(x+half-.5));
   const r0=Math.max(0,Math.ceil(y-half-.5)),r1=Math.min(H-1,Math.floor(y+half-.5));
   for(let r=r0;r<=r1;r++)for(let c=c0;c<=c1;c++){
    const cx=c+.5,cy=r+.5;
    if(Math.abs(cx-x)>half||Math.abs(cy-y)>half)continue;
    const i=idx(c,r);
    if(type==='work'&&nextT[i]!==2){
     nextT[i]=1;nextWork[i]=1;nextSnow[i]=rnd();
     nextMapWorkIds[i]=mapWorkIds.get(row+':'+col)??-1
    }else if(type==='dump'){
     nextT[i]=2;nextWork[i]=0;nextSnow[i]=0;nextMapWorkIds[i]=-1
    }
   }
  }
 };
 apply(areas.work,'work');apply(areas.dump,'dump');
 mapWorkCells=nextMapWorkCells;simWorkMapIds=nextMapWorkIds;mapProgressSignature=null;
 T.set(nextT);WORK.set(nextWork);snow.set(nextSnow);
 BP=[{x:.2,y:.2},{x:11.8,y:.2},{x:11.8,y:7.72},{x:.2,y:7.72}];
 closed=true;buildIN();
 B=null;reset();
 msg('地図上の除雪範囲と雪置き場を反映しました。');
 return true;
}
window.setSnowMapPaint=setMapPaint;
window.isSnowMapLocked=()=>R.started;

// ---- 敷地境界 ----
// 点が敷地境界ポリゴンの内側にあるか判定します。
function pip(x,y){let ins=false;const n=BP.length;
 for(let i=0,j=n-1;i<n;j=i++){const a=BP[i],b=BP[j];
  if((a.y>y)!==(b.y>y)&&x<(b.x-a.x)*(y-a.y)/(b.y-a.y)+a.x)ins=!ins}
 return ins}
// 敷地境界内に含まれるグリッドセルを記録します。
function buildIN(){IN.fill(0);if(!closed||BP.length<3)return;
 for(let r=0;r<H;r++)for(let c=0;c<W;c++)IN[idx(c,r)]=pip((c+.5)*CS,(r+.5)*CS)?1:0}
// 入力した境界を確定してマップを更新します。
function closeB(){
 if(BP.length<3){msg('境界は3点以上で囲んでください。');return}
 closed=true;buildIN();reset();msg('敷地境界を設定しました。次に除雪範囲と雪置き場を敷地内に塗ってください。')}
// 敷地境界を消去します。
function clearB(){BP=[];closed=false;IN.fill(0);reset()}
// クリック位置を敷地境界の頂点として追加します。
function addVertex(e){
 const rc=cv.getBoundingClientRect(),x=(e.clientX-rc.left)/rc.width*W*CS,y=(e.clientY-rc.top)/rc.height*H*CS;
 if(closed){BP=[];closed=false;IN.fill(0);B=null;hd=true}
 if(BP.length>=3&&Math.hypot(x-BP[0].x,y-BP[0].y)<0.35){closeB();return}
 const l=BP[BP.length-1];if(l&&Math.hypot(x-l.x,y-l.y)<0.1)return;
 BP.push({x,y});msg('頂点 '+BP.length+' 個。最初の点の近くをクリック(またはダブルクリック/「境界を閉じる」)で確定します。');draw()}

// ---- 経路計画 ----
// 障害物や敷地外からの距離を計算し、安全余裕を反映します。
function inflate(){B=new Float32Array(W*H).fill(99);BO=new Float32Array(W*H).fill(99);const K=8;
 for(let r=0;r<H;r++)for(let c=0;c<W;c++){const i=idx(c,r),ob=T[i]===3,out=!IN[i];if(!ob&&!out)continue;
  if(out){let deep=true;
   for(let dr=-1;dr<=1&&deep;dr++)for(let dc=-1;dc<=1;dc++){const cc=c+dc,rr=r+dr;if(inb(cc,rr)&&IN[idx(cc,rr)]){deep=false;break}}
   if(deep&&!ob){BO[i]=-BM;continue}}
  for(let dr=-K;dr<=K;dr++)for(let dc=-K;dc<=K;dc++){const cc=c+dc,rr=r+dr;
   if(!inb(cc,rr))continue;const d=Math.hypot(dc,dr),j=idx(cc,rr);
   if(ob&&d<B[j])B[j]=d;
   if(out){const e=d-BM;if(e<BO[j])BO[j]=e}}}
 for(let i=0;i<B.length;i++)if(BO[i]<B[i])B[i]=BO[i]}
// 安全に機体を置ける初期位置を探します。
function setHome(){if(!B)inflate();HOME=null;
 for(let s=0;s<W+H&&!HOME;s++)for(let r=0;r<=s&&r<H;r++){const c=s-r;
  if(c<W&&B[idx(c,r)]>=CLR+1){HOME={x:c*CS+CS/2,y:r*CS+CS/2};break}}}
// 除雪対象の雪が残っているセルか判定します。
const needCell=i=>WORK[i]===1&&T[i]===1&&IN[i]===1&&snow[i]>0.004;
// 経路計画で通行不可とするセルか判定します。
const blk=i=>T[i]===3||T[i]===2||!IN[i]||BAD[i]>=2;
// 除雪対象の雪が残っているか確認します。
function needLeft(){for(let i=0;i<T.length;i++)if(needCell(i))return true;return false}
// 横一列(y)の走行レーン候補。除雪する向き(右・左)ごとに作る。
// 障害物側は車体が当たらないよう、始点は後ろ側に、終点はブレード先端の手前に余裕を取る
function segsAt(y){
 const hw=BW/2,ra=Math.max(0,Math.floor((y-hw-MG)/CS)),rb=Math.min(H-1,Math.floor((y+hw+MG-1e-6)/CS));
 const segs=[];let s=-1,cnt=0;
 for(let c=0;c<=W;c++){
  let ok=false,zc=0;
  if(c<W){let bad=false;
   for(let r=ra;r<=rb;r++){const i=idx(c,r);if(blk(i))bad=true;if(needCell(i))zc++}
   ok=zc>0&&!bad}
  if(ok){if(s<0){s=c;cnt=0}cnt+=zc}
  if(!ok&&s>=0){if(c>s)segs.push({s,e:c-1,cnt});s=-1}}
 const out=[];
 for(const g of segs)for(const d of [1,-1]){
  const sx0=(d>0?g.s:g.e)*CS+CS/2,ex0=(d>0?g.e:g.s)*CS+CS/2;
  let k=0;
  while(k<8){const c=Math.floor((sx0-d*(k+1)*CS)/CS);if(c<0||c>=W)break;let bad=false;
   for(let r=ra;r<=rb;r++)if(blk(idx(c,r))){bad=true;break}
   if(bad)break;k++}
  const room=k>=8?9:CS/2+k*CS;
  let a=sx0-d*Math.min(0.4,room-0.44),b=ex0-d*0.46;
  while((b-a)*d>0&&BO[cellOf({x:a,y})]<CLR)a+=d*CS;
  while((b-a)*d>0&&BO[cellOf({x:b,y})]<CLR)b-=d*CS;
  if((b-a)*d<0.05||BO[cellOf({x:a,y})]<CLR||BO[cellOf({x:b,y})]<CLR)continue;
  out.push({sx:a,ex:b,y,ra,rb,cnt:d>0?g.cnt:0})}
 return out}
// オフセットを使ってレーン候補とカバー範囲を計算します。
function planAt(off){
 if(!B)inflate();
 let r0=H,r1=-1;
 for(let r=0;r<H;r++)for(let c=0;c<W;c++)if(needCell(idx(c,r))){r0=Math.min(r0,r);r1=Math.max(r1,r)}
 if(r1<0)return {lanes:[],cover:0};
 const y0=r0*CS,y1=(r1+1)*CS,hw=BW/2,step=BW-0.06,ys=[],seen=new Set();
 // 重複を避けながらレーンの高さ候補を追加します。
 const addY=y=>{const k=Math.round(y/0.04);if(!seen.has(k)){seen.add(k);ys.push(y)}};
 for(let y=Math.max(hw,y0+hw-off);;y+=step){addY(Math.min(y,Math.max(y0+hw,y1-hw)));if(y>=y1-hw-0.01)break}
 // 障害物のすぐ上・すぐ下を、当たらない程度の間隔で通るレーンを最初から加える
 for(let r=0;r<H;r++)for(let c=0;c<W;c++){const i=idx(c,r);if(T[i]!==3||!IN[i])continue;
  if(r===0||T[i-W]!==3){const y=r*CS-hw-0.08;if(y>=hw&&y>y0-hw-0.5&&y<y1+hw+0.5)addY(y)}
  if(r===H-1||T[i+W]!==3){const y=(r+1)*CS+hw+0.08;if(y<=H*CS-hw&&y>y0-hw-0.5&&y<y1+hw+0.5)addY(y)}}
 ys.sort((p,q)=>p-q);
 const lanes=[];let cover=0;
 for(const y of ys)for(const g of segsAt(y)){lanes.push(g);cover+=g.cnt}
 return {lanes,cover}}
// 現在地から近いレーンから順にたどる(同じ区間の逆向きレーンは、残りの雪が少なければ実行時に省く)
function orderLanes(L){const out=[],rest=L.slice();let cx=R.x,cy=R.y;
 while(rest.length){let bi=0,bd=1e9;
  for(let i=0;i<rest.length;i++){const d=Math.hypot(rest[i].sx-cx,rest[i].y-cy);if(d<bd){bd=d;bi=i}}
  const g=rest.splice(bi,1)[0];out.push(g);cx=g.ex;cy=g.y}
 return out}
// 実行直前に、レーン内に残っている雪の範囲だけに始点を詰める。ほぼ残っていなければ省く
function trimLane(g){const d=g.ex>=g.sx?1:-1;
 const xa=d>0?g.sx+0.38:g.ex-0.38,xb=d>0?g.ex+0.38:g.sx-0.38;
 const c0=Math.max(0,Math.floor(xa/CS)),c1=Math.min(W-1,Math.floor(xb/CS));
 const ra=Math.max(0,Math.floor((g.y-0.36)/CS)),rb=Math.min(H-1,Math.floor((g.y+0.36-1e-6)/CS));
 let lo=W,hi=-1,n=0;
 for(let c=c0;c<=c1;c++)for(let r=ra;r<=rb;r++)if(needCell(idx(c,r))){n++;lo=Math.min(lo,c);hi=Math.max(hi,c)}
 if(n===0)return null;
 const sx=d>0?Math.max(g.sx,lo*CS+CS/2-0.36):Math.min(g.sx,hi*CS+CS/2+0.36);
 if((g.ex-sx)*d<0)return null;
 return {...g,sx}}
// 初回または再計画用の除雪レーンを選びます。
function plan(){
 let best=null;
 for(let k=0;k<6;k++){const r=planAt(k*(BW-0.06)/6);if(!best||r.cover>best.cover)best=r}
 return best&&best.cover>0?orderLanes(best.lanes):[]}

// 経路探索で使う最小値優先キューを作成します。
function Heap(){const a=[];return{
 n:()=>a.length,
 push(d,i){a.push([d,i]);let k=a.length-1;while(k>0){const p=(k-1)>>1;if(a[p][0]<=a[k][0])break;[a[p],a[k]]=[a[k],a[p]];k=p}},
 pop(){const t=a[0],l=a.pop();if(a.length){a[0]=l;let k=0;for(;;){let m=k;const x=2*k+1,y=x+1;
  if(x<a.length&&a[x][0]<a[m][0])m=x;if(y<a.length&&a[y][0]<a[m][0])m=y;if(m===k)break;[a[m],a[k]]=[a[k],a[m]];k=m}}return t}}}

// ブレード幅(6セル)が1ステップで集める雪の量[m³]。進行方向に垂直な6セルを数える
function sweep(c,r,dc,dr){let v=0;const k=(dc&&dr)?0.7071:1;
 for(let t=-2.5;t<=2.5;t+=1){const cc=c+Math.round(-dr*t*k),rr=r+Math.round(dc*t*k);
  if(!inb(cc,rr))continue;const i=idx(cc,rr);
  if(WORK[i]&&T[i]===1&&IN[i]&&snow[i]>0&&snow[i]<=BH)v+=snow[i]}
 return v*CS*CS}
// 雪量や障害物を考慮した最短経路を探索します。
function dijkstra(a,b){
 if(!B)inflate();
 const si=cellOf(a),gi=b?cellOf(b):-1;
 const sc=si%W,sr=(si/W)|0,gc=gi>=0?gi%W:0,gr=gi>=0?(gi/W)|0:0;
 const tolS=Math.max(1,Math.min(CLR,B[si])),tolG=gi>=0?Math.max(1,Math.min(CLR,B[gi])):CLR;
 // セルが経路として通行可能か判定します。
 const okc=(c,r)=>{const j=idx(c,r);if(!IN[j])return false;
  if(snow[j]>BH&&Math.hypot(c-sc,r-sr)>3)return false;   // 赤い(ブレードより高い)雪の山は通らない
  const b=B[j];if(b>=CLR)return true;
  if(b>=tolS&&Math.hypot(c-sc,r-sr)<=5)return true;
  return gi>=0&&b>=tolG&&Math.hypot(c-gc,r-gr)<=5};
 const aware=$('aware').checked,lf=Math.max(0,Math.min(1,R.load/CAP));
 const dist=new Float64Array(W*H).fill(Infinity),prev=new Int32Array(W*H).fill(-1),hp=Heap();
 dist[si]=0;hp.push(0,si);
 while(hp.n()){
  const [d,i]=hp.pop();if(d>dist[i])continue;if(i===gi)break;
  const c=i%W,r=(i/W)|0;
  for(let dr=-1;dr<=1;dr++)for(let dc=-1;dc<=1;dc++){if(!dc&&!dr)continue;
   const nc=c+dc,nr=r+dr;if(!inb(nc,nr))continue;const j=idx(nc,nr);
   if(!okc(nc,nr))continue;
   if(dc&&dr&&(!okc(c+dc,r)||!okc(c,r+dr)))continue;
   const w=((dc&&dr)?1.4142:1)*CS;let cost=w;
   if(B[j]<SOFT)cost+=w*(SOFT-B[j])*0.5;
   if(BAD[j])cost+=w*6*BAD[j];
   // 除雪範囲は空荷でも必ず除雪して通るので、集める雪の量に応じてコストを加える(満載に近いほど重い)
   if(aware&&WORK[j]&&T[j]===1)cost+=sweep(nc,nr,dc,dr)*KS*(1.0+lf*1.5);
   if(T[j]===2)cost+=w*snow[j]*20;
   const nd=d+cost;if(nd<dist[j]){dist[j]=nd;prev[j]=i;hp.push(nd,j)}}}
 return {dist,prev}}
// 2点間の直線が安全に通行できるか確認します。
function los(a,b,thr){
 const n=Math.max(1,Math.ceil(Math.hypot(b.x-a.x,b.y-a.y)/(CS*0.5)));
 for(let k=0;k<=n;k++){const c=Math.floor((a.x+(b.x-a.x)*k/n)/CS),r=Math.floor((a.y+(b.y-a.y)*k/n)/CS);
  if(!inb(c,r))return false;const j=idx(c,r);if(!IN[j]||B[j]<thr)return false}
 return true}
// 2点間の経路にある雪量を合計します。
function snowOn(a,b){
 const n=Math.max(1,Math.ceil(Math.hypot(b.x-a.x,b.y-a.y)/(CS*0.5)));let v=0,last=-1;
 for(let k=0;k<=n;k++){const c=Math.floor((a.x+(b.x-a.x)*k/n)/CS),r=Math.floor((a.y+(b.y-a.y)*k/n)/CS);
  if(!inb(c,r))continue;const j=idx(c,r);if(j!==last&&((T[j]===1&&WORK[j])||T[j]===2)&&IN[j])v+=snow[j];last=j}
 return v}
// グリッド経路を滑らかな走行ポイント列に変換します。
function route0(a,b,mode){
 const gi=cellOf(b),res=dijkstra(a,b);
 if(!isFinite(res.dist[gi]))return null;
 const p=[];for(let i=gi;i>=0;i=res.prev[i])p.push(i);p.reverse();
 const pts=p.map(i=>({x:(i%W)*CS+CS/2,y:((i/W)|0)*CS+CS/2}));
 pts[0]={x:a.x,y:a.y};pts.push({x:b.x,y:b.y});
 const ps=[0];pts.forEach((q,k)=>{const j=cellOf(q);ps.push(ps[k]+((((T[j]===1&&WORK[j])||T[j]===2)&&IN[j])?snow[j]:0))});
 // 直線経路の安全判定に使う障害物距離のしきい値です。
 const th=(q,w)=>Math.min(CLR,B[cellOf(q)],B[cellOf(w)]);
 // 格子状のジグザグを、障害物に当たらない範囲で直線にまとめる(雪の量が増えすぎる近道はしない)
 const aw=$('aware').checked,out=[pts[0]];let i=0;
 while(i<pts.length-1){let j=pts.length-1;
  for(;j>i+1;j--){
   if(!los(pts[i],pts[j],th(pts[i],pts[j])))continue;
   if(aw&&snowOn(pts[i],pts[j])>(ps[j+1]-ps[i])*1.1+0.01)continue;
   break}
  out.push(pts[j]);i=j}
 // 大きく曲がる地点が障害物や境界に近いときは、手前の余裕のある地点で曲がる
 for(let k=1;k<out.length-1;k++){
  const u=out[k-1],v=out[k],w=out[k+1];
  let da=Math.abs(Math.atan2(w.y-v.y,w.x-v.x)-Math.atan2(v.y-u.y,v.x-u.x));if(da>Math.PI)da=2*Math.PI-da;
  if(da<0.6||B[cellOf(v)]>=TURNB)continue;
  const L=Math.hypot(v.x-u.x,v.y-u.y);
  for(let s=CS;s<L;s+=CS){const q={x:v.x+(u.x-v.x)*s/L,y:v.y+(u.y-v.y)*s/L};
   if(B[cellOf(q)]>=TURNB&&los(q,w,th(q,w))){out[k]=q;break}}}
 return out.slice(1).map(q=>({x:q.x,y:q.y,mode}))}
// 最初の曲がりがその場では当たってしまう場合は、向きを変えずに前進し、
// 障害物から離れた安全な地点で向きを変えてから経路をたどる(後退はしない)
function route(a,b,mode){
 const r=route0(a,b,mode);
 if(!r||!r.length||a!==R)return r;
 let da=Math.atan2(r[0].y-a.y,r[0].x-a.x)-a.th;
 while(da>Math.PI)da-=2*Math.PI;while(da<-Math.PI)da+=2*Math.PI;
 if(Math.abs(da)<=0.6)return r;
 let safe=true;
 for(let t=0;Math.abs(t)<=Math.abs(da)&&safe;t+=Math.sign(da)*0.1)if(!footAt(a.x,a.y,a.th+t))safe=false;
 if(safe&&footAt(a.x,a.y,a.th+da))return r;
 for(let s=CS;s<=2.0;s+=CS){
  const q={x:a.x+Math.cos(a.th)*s,y:a.y+Math.sin(a.th)*s};
  if(!footAt(q.x,q.y,a.th))break;
  if(B[cellOf(q)]<TURNB)continue;
  let ok=true;
  for(let t=0;Math.abs(t)<=Math.abs(da)&&ok;t+=Math.sign(da)*0.1)if(!footAt(q.x,q.y,a.th+t))ok=false;
  if(!ok)continue;
  const r2=route0(q,b,mode);
  if(r2)return [{x:q.x,y:q.y,mode}].concat(r2)}
 return r}
// 積載量を下ろせる場所を、低い積み上げ高さを優先しつつ近い順に探します。
function bestDumps(){const res=dijkstra(R,null),tiers=[0.35,0.7,1],candidates=[],seen=new Set();
 for(let k=0;k<tiers.length;k++){
  const lim=CAPH*tiers[k],need=k<tiers.length-1?R.load:Math.min(R.load,0.03);
  const tierCandidates=[];
  for(let i=0;i<T.length;i++)if(T[i]===2&&IN[i]&&isFinite(res.dist[i])&&snow[i]<lim&&dumpRoom(i,lim)>=need){
   tierCandidates.push({i,distance:res.dist[i],x:(i%W)*CS+CS/2,y:((i/W)|0)*CS+CS/2,lim})}
  tierCandidates.sort((a,b)=>a.distance-b.distance);
  const selected=[];
  for(const candidate of tierCandidates){
   if(seen.has(candidate.i))continue;
   if(selected.some(other=>Math.hypot(candidate.x-other.x,candidate.y-other.y)<0.6))continue;
   selected.push(candidate);seen.add(candidate.i);
   if(selected.length===3)break;
  }
  candidates.push(...selected);
 }
 return candidates}

// ---- 動作 ----
// 現在の走行状態に応じて次の目的地を決めます。
function decide(){
 if(R.phase==='dumping'){R.phase='work';
  if(R.resume){const p=R.resume;R.resume=null;const rt=route(R,p,'move');
   if(rt&&R.cur){R.queue=rt.concat([{x:R.cur.ex,y:R.cur.y,mode:'work',end:true}]);return}
   R.cur=null}}
 if(R.needDump){
  R.needDump=false;
  let d=null,rt=null;
  for(const candidate of bestDumps()){
   const candidateRoute=route(R,candidate,'carry');
   if(candidateRoute){d=candidate;rt=candidateRoute;break}
  }
  if(!rt){R.done=true;R.err=true;msg('雪置き場に十分な空きがある安全なルートが見つからず停止しました。');return}
  R.dumpLim=d.lim;R.queue=rt.concat([{x:d.x,y:d.y,mode:'dump'}]);R.phase='dumping';return
 }
 while(R.segs.length){
  R.cur=trimLane(R.segs.shift());
  if(!R.cur)continue;
  const rt=route(R,{x:R.cur.sx,y:R.cur.y},'move');
  if(!rt){R.cur=null;continue}
  R.queue=rt.concat([{x:R.cur.ex,y:R.cur.y,mode:'work',end:true}]);return
 }
 if(R.replans<MAXRE&&needLeft()){R.replans++;const s=plan();
  if(s.length){R.segs=s;R.plan=s.map(g=>({...g}));return decide()}}
 if(R.load>0.001){R.needDump=true;R.resume=null;return decide()}
 if(!R.home){R.home=true;const rt=HOME?route(R,HOME,'move'):null;R.queue=rt||[];return}
 R.done=true}
// 除雪範囲の上を走っている間は、作業・空荷・運搬のどの走行でも雪を集める
function pickup(){
 const nx=-Math.sin(R.th),ny=Math.cos(R.th),fx=Math.cos(R.th)*0.4,fy=Math.sin(R.th)*0.4;
 for(let t=-BW/2;t<=BW/2;t+=0.06){
  const c=Math.floor((R.x+fx+nx*t)/CS),r=Math.floor((R.y+fy+ny*t)/CS);
  if(!inb(c,r))continue;const i=idx(c,r);
  if(WORK[i]&&T[i]===1&&IN[i]&&snow[i]>0&&snow[i]<=BH&&R.load+snow[i]*CS*CS<=CAP){R.load+=snow[i]*CS*CS;snow[i]=0}}}
// 走行中に満杯になったら、その場で雪置き場へ向かう
function checkFull(mode){
 if(R.load<CAP*0.94||R.needDump||R.phase==='dumping'||mode==='dump')return;
 if(mode==='work'&&R.cur)R.resume={x:R.x,y:R.y};
 else{R.resume=null;
  if(mode==='move'){if(R.cur){R.segs.unshift(R.cur);R.cur=null}else R.home=false}}
 R.needDump=true;R.queue=[]}
// 満載分を超えた雪を周囲の雪置き場へ分配します。
function spill(dm){
 if(R.load<CAP*0.97)return;
 const nx=-Math.sin(R.th),ny=Math.cos(R.th),cells=new Set();let n=0;
 for(let t=-BW/2;t<=BW/2+1e-9;t+=CS/2){n++;
  const c=Math.floor((R.x+nx*t)/CS),r=Math.floor((R.y+ny*t)/CS);
  if(inb(c,r)&&WORK[idx(c,r)]&&T[idx(c,r)]===1&&IN[idx(c,r)]&&snow[idx(c,r)]>0.004)cells.add(idx(c,r))}
 if(!cells.size)return;
 const vol=Math.min(R.load,SPILL*(R.load/CAP)*dm*cells.size/n);
 const per=vol/cells.size/(CS*CS);let tot=0;
 cells.forEach(i=>{const add=Math.min(per,Math.max(0,CAPH-snow[i]));snow[i]+=add;tot+=add*CS*CS});R.load-=tot;R.spill+=tot}
// 周囲(半径約0.6m)の雪置き場に、あと積める量。lim=その回に積む高さの上限
function dumpRoom(i,lim){const rc=Math.round(0.6/CS),c0=i%W,r0=(i/W)|0;let v=0;
 for(let dr=-rc;dr<=rc;dr++)for(let dc=-rc;dc<=rc;dc++){const c=c0+dc,r=r0+dr;
  if(inb(c,r)&&T[idx(c,r)]===2&&IN[idx(c,r)])v+=Math.max(0,lim-snow[idx(c,r)])*CS*CS}
 return v}
// 空きの大きいセルほど多く積む(すでに高く積んだ所には積まない)。積めた量を返す
function unload(dt){
 const lim=R.dumpLim||CAPH,amt=Math.min(R.load,0.05*dt),cells=[];let room=0;
 const rc=Math.round(0.6/CS);const c0=Math.floor(R.x/CS),r0=Math.floor(R.y/CS);
 for(let dr=-rc;dr<=rc;dr++)for(let dc=-rc;dc<=rc;dc++){const c=c0+dc,r=r0+dr;
  if(inb(c,r)&&T[idx(c,r)]===2&&IN[idx(c,r)]&&snow[idx(c,r)]<lim){cells.push(idx(c,r));room+=lim-snow[idx(c,r)]}}
 if(!cells.length)return 0;
 let placed=0;
 cells.forEach(i=>{const add=Math.min(lim-snow[i],amt/(CS*CS)*(lim-snow[i])/room);snow[i]+=add;placed+=add*CS*CS});
 R.load-=placed;return placed}
// 座標が敷地境界内にあるか判定します。
function inside(x,y){const c=Math.floor(x/CS),r=Math.floor(y/CS);return inb(c,r)&&IN[idx(c,r)]===1}
// 車体(72cm角)の内部を細かく調べ、敷地の外・障害物に少しでもかかれば不可とする
function footOK(){return footAt(R.x,R.y,R.th)}
// 指定位置・向きで機体全体が安全範囲に収まるか判定します。
function footAt(px,py,th){const c=Math.cos(th),s=Math.sin(th);
 for(let a=-.36;a<=.361;a+=.09)for(let b=-.36;b<=.361;b+=.09){
  const x=px+a*c-b*s,y=py+a*s+b*c,ci=Math.floor(x/CS),ri=Math.floor(y/CS);
  if(!inb(ci,ri))return false;const i=idx(ci,ri);
  if(!IN[i]||T[i]===3)return false}
 return true}
// 境界を越えかけた地点とその前方を「危険」として記録し、以後の経路・レーン計画で避ける
function markBad(x,y,th){
 for(const [px,py] of [[x,y],[x+Math.cos(th)*0.4,y+Math.sin(th)*0.4]]){
  const c0=Math.floor(px/CS),r0=Math.floor(py/CS);
  for(let dr=-3;dr<=3;dr++)for(let dc=-3;dc<=3;dc++){const c=c0+dc,r=r0+dr;
   if(inb(c,r)&&dc*dc+dr*dr<=9){const i=idx(c,r);BAD[i]=Math.min(250,BAD[i]+2)}}}}
// 走ってきた軌跡を逆にたどって後退する
function backUp(dm){let rem=dm;
 while(rem>0&&R.hist.length){const p=R.hist[R.hist.length-1],d=Math.hypot(p.x-R.x,p.y-R.y);
  if(d<=rem){R.x=p.x;R.y=p.y;R.th=p.th;R.hist.pop();rem-=d;R.dist+=d;R.back-=d}
  else{R.x+=(p.x-R.x)/d*rem;R.y+=(p.y-R.y)/d*rem;R.dist+=rem;R.back-=rem;rem=0}}
 if(!R.hist.length)R.back=0}
// 後退完了後に再計画または停止処理を行います。
function afterBack(){const m=R.failMode;
 if(m==='work')R.cur=null;
 else if(m==='carry'){R.needDump=true;R.phase='work'}
 else if(m==='move'){
  if(R.cur){if((R.cur.tries=(R.cur.tries||0)+1)<=2)R.segs.unshift(R.cur);R.cur=null}
  else R.home=false}
 R.queue=[]}
// シミュレーション時間分だけ機体と排雪状態を進めます。
function adv(dm,dt){
 if(R.back>0){backUp(dm);if(R.back<=0){R.back=0;afterBack()}return}
 if(!R.queue.length){decide();if(!R.queue.length)return}
 const w=R.queue[0];
 if(w.mode==='dump'){const before=R.load,pl=unload(dt);
  if(R.load<=5e-4){R.load=0;R.trips++;R.queue.shift()}
  else if(pl<0.2*Math.min(before,0.05*dt)){R.queue.shift();R.needDump=true;R.phase='work'}   // この付近は積める量が少ない。別の場所へ
  return}
 const ox=R.x,oy=R.y,oth=R.th,od=R.dist;
 const dx=w.x-R.x,dy=w.y-R.y,d=Math.hypot(dx,dy);let mv=0;
 let pv=false;
 if(d>0.02){const a=Math.atan2(dy,dx);let da=a-R.th;while(da>Math.PI)da-=2*Math.PI;while(da<-Math.PI)da+=2*Math.PI;if(Math.abs(da)>0.6)pv=true;R.th+=da*0.35}
 if(pv){}
 else if(d<=dm){R.x=w.x;R.y=w.y;mv=d;R.dist+=d;R.queue.shift();if(w.end)R.cur=null}
 else{R.x+=dx/d*dm;R.y+=dy/d*dm;mv=dm;R.dist+=dm}
 if(!footOK()){
  const fx=R.x,fy=R.y,fth=R.th;
  R.x=ox;R.y=oy;R.th=oth;R.dist=od;
  markBad(fx,fy,fth);R.fails++;R.queue=[];
  if(R.fails>FAILMAX){R.done=true;R.err=true;msg('敷地内で安全に進める経路が見つからず停止しました。');return}
  R.failMode=w.mode;
  if(R.load>1e-4){afterBack();msg('雪を積んでいるため後退せず、その場で向きを変えて別ルートに切り替えます。');return}
  R.back=BACK;
  msg('機体が敷地の外へ出そうになったため、後退して別ルートに切り替えます。');return}
 const lp=R.hist[R.hist.length-1];
 if(!lp||Math.hypot(lp.x-R.x,lp.y-R.y)>=0.03){R.hist.push({x:R.x,y:R.y,th:R.th});if(R.hist.length>60)R.hist.shift()}
 if(w.mode==='carry'&&R.load>1e-6)spill(mv);
 if(mv>0){pickup();checkFull(w.mode)}}

// アニメーションフレームごとに状態・描画・統計を更新します。
function tick(ts){
 if(running&&!R.done){const wallDt=Math.max(0,(ts-last)/1000),dt=Math.min(0.05,wallDt)*$('spd').value;
  const n=Math.max(1,Math.ceil(V0*dt/0.04));
  for(let k=0;k<n;k++){adv(V0*dt/n,dt/n);R.t+=wallDt/n;if(R.done)break}
  if(R.done){running=false;$('run').textContent='▶ 走行開始';stats();
   if(!R.err)msg('走行を終了しました。除雪進捗 '+$('s_p').textContent+'(運搬中に落とした雪 '+Math.round(R.spill*1000)+' L、再除雪の計画 '+R.replans+' 回、後退 '+R.fails+' 回)。境界付近は安全のため一部を除雪しない場合があります。')}
  stats()}
 last=ts;draw();requestAnimationFrame(tick)}

// 走行の開始・一時停止と開始条件の検証を行います。
function start(){
 if(R.done)reset();
 if(!R.started){
  if(!closed){msg('敷地の境界が未設定です。「敷地境界(線)」で角を順にクリックして囲んでください。');return}
  if(hd){B=null;setHome();hd=false;R.x=HOME?HOME.x:R.x;R.y=HOME?HOME.y:R.y;R.hist=[{x:R.x,y:R.y,th:R.th}]}
  if(!HOME){msg('敷地内に機体が置ける場所がありません。敷地を広げてください。');return}
  countZone();
  let hasZ=false,hasD=false;for(let i=0;i<T.length;i++){if(WORK[i]&&T[i]===1&&IN[i])hasZ=true;if(T[i]===2&&IN[i])hasD=true}
  if(!hasZ){msg('敷地内に除雪範囲がありません。「除雪範囲」で敷地内を塗ってください。');return}
  if(!hasD){msg('敷地内に雪置き場がありません。「雪置き場」で敷地内を塗ってください。');return}
  inflate();R.segs=plan();R.plan=R.segs.map(s=>({...s}));R.started=true;
  if(!R.segs.length){msg('走行できるレーンがありません(範囲が狭すぎるか、境界・障害物で塞がれています)。');R.started=false;return}
  msg('走行レーン数: '+R.segs.length)}
 running=!running;$('run').textContent=running?'⏸ 一時停止':'▶ 再開'}

// ---- 描画 ----
// マップ、経路、境界、機体をキャンバスに描画します。
function draw(){
 if(hd&&R&&!R.started){B=null;setHome();hd=false;if(HOME){R.x=HOME.x;R.y=HOME.y;R.hist=[{x:R.x,y:R.y,th:R.th}]}}
 if(window.operatingMode==='demo'&&typeof window.updateDemoSnowplowPosition==='function')window.updateDemoSnowplowPosition(R.x,R.y);
 if(cv.closest('[hidden]'))return;
 const cols=['#cdd4da','#7d8892','#c9a063','#4a545e'];
 for(let r=0;r<H;r++)for(let c=0;c<W;c++){const i=idx(c,r),t=T[i];
  ctx.fillStyle=cols[t];ctx.fillRect(c*PX,r*PX,PX,PX);
  const s=snow[i];
  if(s>0.004){const over=s>BH;ctx.fillStyle=over?'rgba(255,120,120,.85)':'rgba(255,255,255,'+Math.min(1,0.4+s*1.6).toFixed(2)+')';ctx.fillRect(c*PX,r*PX,PX,PX)}
  if(closed&&!IN[i]){ctx.fillStyle='rgba(20,25,30,.5)';ctx.fillRect(c*PX,r*PX,PX,PX)}}
 const m=PX/CS;
 if(R.plan.length){ctx.strokeStyle='rgba(30,110,200,.55)';ctx.setLineDash([4,3]);ctx.lineWidth=1;
  R.plan.forEach(s=>{ctx.beginPath();ctx.moveTo(s.sx*m,s.y*m);ctx.lineTo(s.ex*m,s.y*m);ctx.stroke()});ctx.setLineDash([])}
 if(R.queue.length){let px=R.x,py=R.y;ctx.lineWidth=2;ctx.setLineDash([]);
  for(const w of R.queue){if(w.mode==='dump'||w.mode==='work')break;
   ctx.strokeStyle=w.mode==='carry'?'rgba(232,112,10,.9)':'rgba(42,143,74,.9)';
   ctx.beginPath();ctx.moveTo(px*m,py*m);ctx.lineTo(w.x*m,w.y*m);ctx.stroke();px=w.x;py=w.y}}
 if(BP.length){ctx.strokeStyle='#d11a5a';ctx.fillStyle='#d11a5a';ctx.lineWidth=2.5;ctx.setLineDash([]);
  ctx.beginPath();BP.forEach((p,k)=>k?ctx.lineTo(p.x*m,p.y*m):ctx.moveTo(p.x*m,p.y*m));
  if(closed)ctx.closePath();ctx.stroke();
  BP.forEach(p=>{ctx.beginPath();ctx.arc(p.x*m,p.y*m,3.5,0,7);ctx.fill()})}
 if(HOME){ctx.fillStyle='#2a8f4a';ctx.font='11px sans-serif';ctx.fillText('H',HOME.x*m-3,HOME.y*m-14)}
 ctx.save();ctx.translate(R.x*m,R.y*m);ctx.rotate(R.th);
 ctx.fillStyle='#e8700a';ctx.fillRect(-0.36*m,-0.36*m,0.72*m,0.72*m);
 ctx.fillStyle='#222';ctx.fillRect(-0.3*m,-0.36*m,0.6*m,0.08*m);ctx.fillRect(-0.3*m,0.28*m,0.6*m,0.08*m);
 ctx.fillStyle='#f2f2f2';ctx.strokeStyle='#333';ctx.lineWidth=1;
 ctx.fillRect(0.3*m,-BW/2*m,0.06*m,BW*m);ctx.strokeRect(0.3*m,-BW/2*m,0.06*m,BW*m);
 ctx.restore();
 ctx.fillStyle='rgba(0,0,0,.45)';ctx.fillRect(R.x*m-14,R.y*m-0.5*m-8,28,5);
 ctx.fillStyle='#fff';ctx.fillRect(R.x*m-14,R.y*m-0.5*m-8,28*Math.min(1,R.load/CAP),5)}
// 走行進捗と積載量などの統計表示を更新します。
function stats(){
 let rem=0,rv=0;for(let i=0;i<T.length;i++)if(needCell(i)){rem++;rv+=snow[i]*CS*CS}
 syncMapProgress();
 const p=zone0?Math.round((1-rem/zone0)*100):0;
 $('s_p').textContent=p+'%';$('pg').style.width=p+'%';
 const t=Math.floor(R.t);$('s_t').textContent=Math.floor(t/60)+':'+String(t%60).padStart(2,'0');
 $('s_l').textContent=Math.round(R.load*1000)+' / '+Math.round(CAP*1000)+' L ('+(R.load*KG).toFixed(1)+' kg)';$('s_n').textContent=R.trips;$('s_d').textContent=R.dist.toFixed(0)+' m';
 $('s_a').textContent=Math.round(R.spill*1000)+' L';$('s_m').textContent=Math.round(rv*1000)+' L';$('s_z').textContent=(zone0*CS*CS).toFixed(1)+' m² / '+Math.round(total0*CS*CS*1000)+' L';$('s_r').textContent=R.replans+' 回';$('s_b').textContent=R.fails+' 回';$('s_eta').textContent=estimateWorkMinutes()}

// ---- マップ編集 ----
let drawing=false;
// 選択中のツールでマップ上のセルを塗ります。
function paint(e){
 const rc=cv.getBoundingClientRect(),c0=Math.floor((e.clientX-rc.left)/rc.width*W),r0=Math.floor((e.clientY-rc.top)/rc.height*H);
 const b=+$('brush').value-1;
 for(let dr=-b;dr<=b;dr++)for(let dc=-b;dc<=b;dc++){const c=c0+dc,r=r0+dr;
  if(inb(c,r)){const i=idx(c,r);if(T[i]!==tool){set(c,r,tool)}}}
 B=null;hd=true;countZone()}
// キャンバス操作と各ボタン・設定項目のイベントを登録します。
cv.addEventListener('pointerdown',e=>{if(R.started)return msgLock();
 if(tool===4){addVertex(e);return}
 drawing=true;cv.setPointerCapture(e.pointerId);paint(e)});
cv.addEventListener('pointermove',e=>{if(drawing)paint(e)});
cv.addEventListener('pointerup',()=>{drawing=false});
cv.addEventListener('dblclick',()=>{if(tool===4&&!closed&&!R.started){if(BP.length>3)BP.pop();closeB()}});
// 走行中に編集操作が行われた場合の案内を表示します。
function msgLock(){msg('走行中・走行後はマップを編集できません。「リセット」を押してください。')}
document.querySelectorAll('#tools button[data-t]').forEach(b=>b.onclick=()=>{
 document.querySelectorAll('#tools button[data-t]').forEach(x=>x.classList.remove('on'));b.classList.add('on');tool=+b.dataset.t;
 if(tool===4)msg('敷地の角を順にクリックして線を引き、最初の点の近くをクリック(またはダブルクリック)で閉じます。')});
$('bclose').onclick=()=>{if(R.started)return msgLock();if(!closed)closeB()};
$('bclr').onclick=()=>{if(R.started)return msgLock();clearB();msg('敷地境界を消しました。')};
$('run').onclick=start;
$('rst').onclick=()=>{for(let i=0;i<T.length;i++)if(T[i]===1)snow[i]=rnd();else if(T[i]===2)snow[i]=0;B=null;reset()};
$('smp').onclick=()=>{if(typeof window.resetMapPaint==='function'){if(R.started)$('rst').click();window.resetMapPaint()}else sample()};
$('clr').onclick=()=>{T.fill(0);WORK.fill(0);snow.fill(0);BP=[];closed=false;IN.fill(0);B=null;reset();if(typeof window.clearMapPaint==='function')window.clearMapPaint()};
$('settingsToggle').onclick=()=>$('settingsDialog').showModal();
$('spd').oninput=()=>{$('spdv').textContent=$('spd').value+'x';stats()};
$('capacity').oninput=()=>{
 if(R.started){$('capacity').value=String(Math.round(CAP*1000));return msg('積載量は走行中・走行後に変更できません。「リセット」を押してください。')}
 CAP=Number($('capacity').value)/1000;
 $('capacityValue').textContent=Math.round(CAP*1000)+' L';
 forecastBaseSeconds=null;stats()};
$('depth').oninput=()=>{$('depv').textContent=$('depth').value+' cm';if(R.started)return msgLock();for(let i=0;i<T.length;i++)if(T[i]===1)snow[i]=rnd();B=null;reset()};
sample();requestAnimationFrame(tick);
})();
