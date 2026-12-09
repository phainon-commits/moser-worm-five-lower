import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0136
def c1124 : Cut := ⟨1124,[(56593902016227524,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4978166438104664,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]⟩
def f1124 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t1124 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)
def c1145 : Cut := ⟨1145,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-2152720621883098,0)]⟩
def f1145 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1145 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done))
def c1154 : Cut := ⟨1154,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,-34078197948357),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f1154 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t1154 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)
def c1214 : Cut := ⟨1214,[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8394022275971483,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f1214 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t1214 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done)
def c1258 : Cut := ⟨1258,[(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(13598483966856391,16318180760227669),(-7948069355685793,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f1258 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t1258 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))
def c1270 : Cut := ⟨1270,[(64847179393594037,66026219018932111),(328952055469322472,332489174345336692),(884279719003555,1768559438007110),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9161847101337371),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]⟩
def f1270 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1270 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done)
def c1288 : Cut := ⟨1288,[(70742377520284405,75458536021636699),(318340698841279812,320109258279286922),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f1288 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t1288 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done .done) .done)) .done)
def c1317 : Cut := ⟨1317,[(66026219018932111,75458536021636699),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-12909686506311749,-8610882487532389),(-2719696793371279,0),(2152720621883097,3229080932824645)]⟩
def f1317 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t1317 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))
def cuts : List Cut := [c1124,c1145,c1154,c1214,c1258,c1270,c1288,c1317]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1124,t1124,c1124.box),(f1145,t1145,c1145.box),(f1154,t1154,c1154.box),(f1214,t1214,c1214.box),(f1258,t1258,c1258.box),(f1270,t1270,c1270.box),(f1288,t1288,c1288.box),(f1317,t1317,c1317.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1124 : FifthStrict.CornerKernel.rawCheck f1124 t1124 c1124.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1124 : StrictCut c1124 := physical c1124 f1124 t1124 check1124
theorem check1145 : FifthStrict.CornerKernel.rawCheck f1145 t1145 c1145.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1145 : StrictCut c1145 := physical c1145 f1145 t1145 check1145
theorem check1154 : FifthStrict.CornerKernel.rawCheck f1154 t1154 c1154.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1154 : StrictCut c1154 := physical c1154 f1154 t1154 check1154
theorem check1214 : FifthStrict.CornerKernel.rawCheck f1214 t1214 c1214.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1214 : StrictCut c1214 := physical c1214 f1214 t1214 check1214
theorem check1258 : FifthStrict.CornerKernel.rawCheck f1258 t1258 c1258.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1258 : StrictCut c1258 := physical c1258 f1258 t1258 check1258
theorem check1270 : FifthStrict.CornerKernel.rawCheck f1270 t1270 c1270.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1270 : StrictCut c1270 := physical c1270 f1270 t1270 check1270
theorem check1288 : FifthStrict.CornerKernel.rawCheck f1288 t1288 c1288.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1288 : StrictCut c1288 := physical c1288 f1288 t1288 check1288
theorem check1317 : FifthStrict.CornerKernel.rawCheck f1317 t1317 c1317.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1317 : StrictCut c1317 := physical c1317 f1317 t1317 check1317
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1124
  · exact area1145
  · exact area1154
  · exact area1214
  · exact area1258
  · exact area1270
  · exact area1288
  · exact area1317
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0136
