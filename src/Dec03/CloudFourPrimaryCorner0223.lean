import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0223
def c1328 : Cut := ⟨1328,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-714422942424380),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f1328 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 12, 9, 5, 10]⟩,(.rotate 1 .terminal)⟩]
def t1328 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (1,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done)) .done) .done)
def c1343 : Cut := ⟨1343,[(66026219018932111,75458536021636699),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-15604866063599593,-8610882487532389)]⟩
def f1343 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 3, 5]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩]
def t1343 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,1) (.branch (2,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done) .done) .done))
def c1383 : Cut := ⟨1383,[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-12302031300973367,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-161745519609115)]⟩
def f1383 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩]
def t1383 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (2,3) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done))) .done)
def c1397 : Cut := ⟨1397,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1397 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t1397 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) (.branch (0,1) (.branch (1,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done) .done) .done)))
def c1515 : Cut := ⟨1515,[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19437794678493656),(-12109053498092422,-11839963420357035),(-17376528113811618,-16318180760227671),(-12503227632742307,-11124958973148767),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f1515 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 8, 0]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t1515 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (1,0) .done (.branch (0,3) (.branch (2,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done)) .done) .done)
def c1526 : Cut := ⟨1526,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-15391725465042925,-13598483966856393),(-10763603109415486,-9996059308666344),(-1359848396685640,0),(-2152720621883098,-1339841785844993)]⟩
def f1526 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩]
def t1526 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))) .done) .done)
def c2057 : Cut := ⟨2057,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-8341792409797002),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]⟩
def f2057 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2057 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done) .done)))
def c2124 : Cut := ⟨2124,[(4716158501352293,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f2124 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 7, 4, 8, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t2124 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (0,0) (.branch (1,3) (.branch (0,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done) .done) .done))
def cuts : List Cut := [c1328,c1343,c1383,c1397,c1515,c1526,c2057,c2124]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1328,t1328,c1328.box),(f1343,t1343,c1343.box),(f1383,t1383,c1383.box),(f1397,t1397,c1397.box),(f1515,t1515,c1515.box),(f1526,t1526,c1526.box),(f2057,t2057,c2057.box),(f2124,t2124,c2124.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1328 : FifthStrict.CornerKernel.rawCheck f1328 t1328 c1328.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1328 : StrictCut c1328 := physical c1328 f1328 t1328 check1328
theorem check1343 : FifthStrict.CornerKernel.rawCheck f1343 t1343 c1343.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1343 : StrictCut c1343 := physical c1343 f1343 t1343 check1343
theorem check1383 : FifthStrict.CornerKernel.rawCheck f1383 t1383 c1383.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1383 : StrictCut c1383 := physical c1383 f1383 t1383 check1383
theorem check1397 : FifthStrict.CornerKernel.rawCheck f1397 t1397 c1397.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1397 : StrictCut c1397 := physical c1397 f1397 t1397 check1397
theorem check1515 : FifthStrict.CornerKernel.rawCheck f1515 t1515 c1515.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1515 : StrictCut c1515 := physical c1515 f1515 t1515 check1515
theorem check1526 : FifthStrict.CornerKernel.rawCheck f1526 t1526 c1526.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1526 : StrictCut c1526 := physical c1526 f1526 t1526 check1526
theorem check2057 : FifthStrict.CornerKernel.rawCheck f2057 t2057 c2057.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2057 : StrictCut c2057 := physical c2057 f2057 t2057 check2057
theorem check2124 : FifthStrict.CornerKernel.rawCheck f2124 t2124 c2124.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2124 : StrictCut c2124 := physical c2124 f2124 t2124 check2124
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1328
  · exact area1343
  · exact area1383
  · exact area1397
  · exact area1515
  · exact area1526
  · exact area2057
  · exact area2124
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0223
