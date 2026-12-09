import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0176
def c1130 : Cut := ⟨1130,[(58951981266903670,61310060517579817),(334699873642845579,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1130 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t1130 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)))
def c1179 : Cut := ⟨1179,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373022146171638),(0,5439393586742556),(-4305441243766195,0)]⟩
def f1179 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t1179 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,3) (.branch (1,0) (.branch (0,1) .done .done) .done) .done)) .done)
def c1223 : Cut := ⟨1223,[(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f1223 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1223 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)))
def c1296 : Cut := ⟨1296,[(0,4716158501352293),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]⟩
def f1296 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t1296 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done))
def c1310 : Cut := ⟨1310,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-7435533056781237,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f1310 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t1310 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done))))
def c1315 : Cut := ⟨1315,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-16318180760227671,-14958332363542032),(-1729932776928721,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1177315882492447),(-8159090380113836,-5439393586742557),(4305441243766194,4843621399236968)]⟩
def f1315 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 6, 2, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t1315 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done))
def c1345 : Cut := ⟨1345,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6376862164600059,-4305441243766195),(8159090380113834,10878787173485113),(-9687242798473938,-9149062643003164),(0,4507612514782469),(-8146655040822740,-4305441243766195)]⟩
def f1345 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 9, 3, 5, 4]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t1345 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,0) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done))
def c1346 : Cut := ⟨1346,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-4380136866321850),(0,5439393586742556),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]⟩
def f1346 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 7, 2, 12, 9, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩]
def t1346 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (2,0) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done))
def cuts : List Cut := [c1130,c1179,c1223,c1296,c1310,c1315,c1345,c1346]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1130,t1130,c1130.box),(f1179,t1179,c1179.box),(f1223,t1223,c1223.box),(f1296,t1296,c1296.box),(f1310,t1310,c1310.box),(f1315,t1315,c1315.box),(f1345,t1345,c1345.box),(f1346,t1346,c1346.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1130 : FifthStrict.CornerKernel.rawCheck f1130 t1130 c1130.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1130 : StrictCut c1130 := physical c1130 f1130 t1130 check1130
theorem check1179 : FifthStrict.CornerKernel.rawCheck f1179 t1179 c1179.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1179 : StrictCut c1179 := physical c1179 f1179 t1179 check1179
theorem check1223 : FifthStrict.CornerKernel.rawCheck f1223 t1223 c1223.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1223 : StrictCut c1223 := physical c1223 f1223 t1223 check1223
theorem check1296 : FifthStrict.CornerKernel.rawCheck f1296 t1296 c1296.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1296 : StrictCut c1296 := physical c1296 f1296 t1296 check1296
theorem check1310 : FifthStrict.CornerKernel.rawCheck f1310 t1310 c1310.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1310 : StrictCut c1310 := physical c1310 f1310 t1310 check1310
theorem check1315 : FifthStrict.CornerKernel.rawCheck f1315 t1315 c1315.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1315 : StrictCut c1315 := physical c1315 f1315 t1315 check1315
theorem check1345 : FifthStrict.CornerKernel.rawCheck f1345 t1345 c1345.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1345 : StrictCut c1345 := physical c1345 f1345 t1345 check1345
theorem check1346 : FifthStrict.CornerKernel.rawCheck f1346 t1346 c1346.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1346 : StrictCut c1346 := physical c1346 f1346 t1346 check1346
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1130
  · exact area1179
  · exact area1223
  · exact area1296
  · exact area1310
  · exact area1315
  · exact area1345
  · exact area1346
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0176
