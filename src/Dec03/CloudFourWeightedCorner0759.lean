import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0759
def c33052 : Cut := ⟨33052,[(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33052 : AnnotatedLeaf := [⟨⟨6266653539550215,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21759343094432824,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9137036095580080,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14796721642459284,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20097839665905531,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33052 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,3) (.branch (0,1) .done .done) .done) .done))
def c33057 : Cut := ⟨33057,[(58362461454234633,58951981266903670),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33057 : AnnotatedLeaf := [⟨⟨18793201976611099,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1527334854425482,[0, 6, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5996736240365355,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27754917622265938,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17985403344260059,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t33057 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done)
def c33145 : Cut := ⟨33145,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33145 : AnnotatedLeaf := [⟨⟨14424048052345762,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4116428558228802,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29270634126389909,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3666036673527202,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20580446627436259,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33145 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c33154 : Cut := ⟨33154,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33154 : AnnotatedLeaf := [⟨⟨3404792006791846,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8656790957154704,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8987060526301677,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15739364661347928,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35269585886331778,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t33154 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done))
def c33246 : Cut := ⟨33246,[(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f33246 : AnnotatedLeaf := [⟨⟨4789081803732277,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7501900270119889,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10266064383996889,[0, 9, 2, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13780381487282505,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35720166092796374,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33246 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,3) .done .done))))
def c33621 : Cut := ⟨33621,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f33621 : AnnotatedLeaf := [⟨⟨15189557277313637,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16192294469926452,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19575330700428143,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15477826131932296,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5622585458327407,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33621 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))
def c33904 : Cut := ⟨33904,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f33904 : AnnotatedLeaf := [⟨⟨16225667960797413,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14518248426204338,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6428810717927416,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6306976818791998,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28577890114206769,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33904 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,0) .done .done) (.branch (2,0) .done .done)))
def c33906 : Cut := ⟨33906,[(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33906 : AnnotatedLeaf := [⟨⟨5135890819707288,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18295006200990799,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16001346113316286,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1891996142585137,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30733354761328425,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33906 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))
def cuts : List Cut := [c33052,c33057,c33145,c33154,c33246,c33621,c33904,c33906]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33052,t33052,c33052.box),(f33057,t33057,c33057.box),(f33145,t33145,c33145.box),(f33154,t33154,c33154.box),(f33246,t33246,c33246.box),(f33621,t33621,c33621.box),(f33904,t33904,c33904.box),(f33906,t33906,c33906.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33052 : FifthStrict.CornerKernel.rawCheck f33052 t33052 c33052.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33052 : StrictCut c33052 := physical c33052 f33052 t33052 check33052
theorem check33057 : FifthStrict.CornerKernel.rawCheck f33057 t33057 c33057.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33057 : StrictCut c33057 := physical c33057 f33057 t33057 check33057
theorem check33145 : FifthStrict.CornerKernel.rawCheck f33145 t33145 c33145.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33145 : StrictCut c33145 := physical c33145 f33145 t33145 check33145
theorem check33154 : FifthStrict.CornerKernel.rawCheck f33154 t33154 c33154.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33154 : StrictCut c33154 := physical c33154 f33154 t33154 check33154
theorem check33246 : FifthStrict.CornerKernel.rawCheck f33246 t33246 c33246.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33246 : StrictCut c33246 := physical c33246 f33246 t33246 check33246
theorem check33621 : FifthStrict.CornerKernel.rawCheck f33621 t33621 c33621.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33621 : StrictCut c33621 := physical c33621 f33621 t33621 check33621
theorem check33904 : FifthStrict.CornerKernel.rawCheck f33904 t33904 c33904.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33904 : StrictCut c33904 := physical c33904 f33904 t33904 check33904
theorem check33906 : FifthStrict.CornerKernel.rawCheck f33906 t33906 c33906.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33906 : StrictCut c33906 := physical c33906 f33906 t33906 check33906
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33052
  · exact area33057
  · exact area33145
  · exact area33154
  · exact area33246
  · exact area33621
  · exact area33904
  · exact area33906
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0759
