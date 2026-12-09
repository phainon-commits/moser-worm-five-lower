import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0041
def c1186 : Cut := ⟨1186,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1460858191576051),(0,2719696793371278),(-3781507595212659,0)]⟩
def f1186 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1186 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c1224 : Cut := ⟨1224,[(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(13978111114421900,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f1224 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1224 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c1286 : Cut := ⟨1286,[(69563337894946331,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11518085750669311),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f1286 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 11, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t1286 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c1304 : Cut := ⟨1304,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2047136070491202),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f1304 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 10, 11]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t1304 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c1309 : Cut := ⟨1309,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(215764251436867428,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4143055852722022,0),(-4079545190056918,-2719696793371279),(4305441243766194,5970084796464970)]⟩
def f1309 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 10, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t1309 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c1333 : Cut := ⟨1333,[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8591876576528945,-1841013881593828),(0,5439393586742556),(-14372828203042863,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]⟩
def f1333 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 0, 2, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 5 9 true (.side 1 true) .terminal (.cut 0 2 true (.side 11 true) .terminal (.cut 0 4 true (.side 2 true) .terminal .terminal)))⟩]
def t1333 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def c1347 : Cut := ⟨1347,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-7363861691447352,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f1347 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 9, 1, 3, 5, 4]⟩,(.cut 3 8 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩]
def t1347 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c1371 : Cut := ⟨1371,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10762082694181286,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5853073351810539),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f1371 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t1371 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def cuts : List Cut := [c1186,c1224,c1286,c1304,c1309,c1333,c1347,c1371]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1186,t1186,c1186.box),(f1224,t1224,c1224.box),(f1286,t1286,c1286.box),(f1304,t1304,c1304.box),(f1309,t1309,c1309.box),(f1333,t1333,c1333.box),(f1347,t1347,c1347.box),(f1371,t1371,c1371.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1186 : FifthStrict.CornerKernel.rawCheck f1186 t1186 c1186.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1186 : StrictCut c1186 := physical c1186 f1186 t1186 check1186
theorem check1224 : FifthStrict.CornerKernel.rawCheck f1224 t1224 c1224.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1224 : StrictCut c1224 := physical c1224 f1224 t1224 check1224
theorem check1286 : FifthStrict.CornerKernel.rawCheck f1286 t1286 c1286.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1286 : StrictCut c1286 := physical c1286 f1286 t1286 check1286
theorem check1304 : FifthStrict.CornerKernel.rawCheck f1304 t1304 c1304.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1304 : StrictCut c1304 := physical c1304 f1304 t1304 check1304
theorem check1309 : FifthStrict.CornerKernel.rawCheck f1309 t1309 c1309.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1309 : StrictCut c1309 := physical c1309 f1309 t1309 check1309
theorem check1333 : FifthStrict.CornerKernel.rawCheck f1333 t1333 c1333.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1333 : StrictCut c1333 := physical c1333 f1333 t1333 check1333
theorem check1347 : FifthStrict.CornerKernel.rawCheck f1347 t1347 c1347.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1347 : StrictCut c1347 := physical c1347 f1347 t1347 check1347
theorem check1371 : FifthStrict.CornerKernel.rawCheck f1371 t1371 c1371.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1371 : StrictCut c1371 := physical c1371 f1371 t1371 check1371
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1186
  · exact area1224
  · exact area1286
  · exact area1304
  · exact area1309
  · exact area1333
  · exact area1347
  · exact area1371
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0041
