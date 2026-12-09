import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0005
def c1048 : Cut := ⟨1048,[(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(16145404664123228,16683584819594002),(-9423113525800091,-5439393586742557),(1186541416257123,4305441243766194)]⟩
def f1048 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 1, 11, 5, 12]⟩,.terminal⟩]
def t1048 : CornerProof.Search := (.branch (2,3) .done .done)
def c1051 : Cut := ⟨1051,[(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10763603109415485,11301783264886259),(-14656295572228667,-13598483966856393),(14492822832090462,15069044353181679),(-4687587885107240,-2719696793371279),(3543318335816526,4305441243766194)]⟩
def f1051 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t1051 : CornerProof.Search := (.branch (2,3) .done .done)
def c1065 : Cut := ⟨1065,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,9827555507312412),(-13598483966856393,-10878787173485114),(11545783248665610,12916323731298582),(-2719696793371279,0),(4305441243766194,6103799911993331)]⟩
def f1065 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 0]⟩,(.rotate 1 .terminal)⟩]
def t1065 : CornerProof.Search := (.branch (2,3) .done .done)
def c1090 : Cut := ⟨1090,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15828877270792823),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f1090 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t1090 : CornerProof.Search := (.branch (1,1) .done .done)
def c1182 : Cut := ⟨1182,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-11941140208721629,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f1182 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t1182 : CornerProof.Search := (.branch (1,1) .done .done)
def c1271 : Cut := ⟨1271,[(64847179393594037,66026219018932111),(328952055469322472,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6793703816894426,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7909158975481252),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]⟩
def f1271 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5]⟩,(.rotate 4 .terminal)⟩]
def t1271 : CornerProof.Search := (.branch (1,0) .done .done)
def c1295 : Cut := ⟨1295,[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21323721337875386),(9071992002148016,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f1295 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t1295 : CornerProof.Search := (.branch (0,3) .done .done)
def c1306 : Cut := ⟨1306,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2709793557934675),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f1306 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩]
def t1306 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c1048,c1051,c1065,c1090,c1182,c1271,c1295,c1306]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1048,t1048,c1048.box),(f1051,t1051,c1051.box),(f1065,t1065,c1065.box),(f1090,t1090,c1090.box),(f1182,t1182,c1182.box),(f1271,t1271,c1271.box),(f1295,t1295,c1295.box),(f1306,t1306,c1306.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1048 : FifthStrict.CornerKernel.rawCheck f1048 t1048 c1048.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1048 : StrictCut c1048 := physical c1048 f1048 t1048 check1048
theorem check1051 : FifthStrict.CornerKernel.rawCheck f1051 t1051 c1051.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1051 : StrictCut c1051 := physical c1051 f1051 t1051 check1051
theorem check1065 : FifthStrict.CornerKernel.rawCheck f1065 t1065 c1065.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1065 : StrictCut c1065 := physical c1065 f1065 t1065 check1065
theorem check1090 : FifthStrict.CornerKernel.rawCheck f1090 t1090 c1090.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1090 : StrictCut c1090 := physical c1090 f1090 t1090 check1090
theorem check1182 : FifthStrict.CornerKernel.rawCheck f1182 t1182 c1182.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1182 : StrictCut c1182 := physical c1182 f1182 t1182 check1182
theorem check1271 : FifthStrict.CornerKernel.rawCheck f1271 t1271 c1271.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1271 : StrictCut c1271 := physical c1271 f1271 t1271 check1271
theorem check1295 : FifthStrict.CornerKernel.rawCheck f1295 t1295 c1295.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1295 : StrictCut c1295 := physical c1295 f1295 t1295 check1295
theorem check1306 : FifthStrict.CornerKernel.rawCheck f1306 t1306 c1306.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1306 : StrictCut c1306 := physical c1306 f1306 t1306 check1306
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1048
  · exact area1051
  · exact area1065
  · exact area1090
  · exact area1182
  · exact area1271
  · exact area1295
  · exact area1306
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0005
