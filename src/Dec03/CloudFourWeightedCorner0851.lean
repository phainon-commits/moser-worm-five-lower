import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0851
def c29864 : Cut := ⟨29864,[(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29864 : AnnotatedLeaf := [⟨⟨23783298575450652,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9738961920421877,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7142902051304034,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31392431490751371,[0, 9, 2, 7, 1, 11, 5, 6, 12]⟩,(.cut 4 8 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩]
def t29864 : CornerProof.Search := (.branch (0,3) (.branch (1,3) (.branch (0,0) (.branch (0,1) (.branch (2,3) .done .done) .done) .done) .done) .done)
def c29885 : Cut := ⟨29885,[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f29885 : AnnotatedLeaf := [⟨⟨17033002685550238,[0, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32013936670067002,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17334632891889243,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5676021790421451,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t29885 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)))
def c29963 : Cut := ⟨29963,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-9014517604135471),(-13598483966856393,-12238635570170754),(-11032693187150874,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f29963 : AnnotatedLeaf := [⟨⟨54372948228470891,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4720227957593787,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨9228583025882816,[4, 0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨3735834825980440,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t29963 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done))
def c30072 : Cut := ⟨30072,[(0,9432317002704587),(438602740625763297,445676978377791737),(0,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15725779426971176),(-17678029156913310,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8609269838577820)]⟩
def f30072 : AnnotatedLeaf := [⟨⟨19580946043772607,[0, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5486348770462216,[0, 6, 1, 11, 7, 8, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7622853265289146,[9, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39367445958403965,[0, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30072 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done) .done) .done)
def c30312 : Cut := ⟨30312,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-613124376725861)]⟩
def f30312 : AnnotatedLeaf := [⟨⟨14972256088466776,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1856472541357973,[6, 2, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4447313783342807,[0, 6, 2, 1, 11, 3, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨50781551624760378,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30312 : CornerProof.Search := (.branch (0,0) (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done) .done)
def c30334 : Cut := ⟨30334,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f30334 : AnnotatedLeaf := [⟨⟨1212480853074084,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25848372231056091,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨39008479773351911,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5988261180445848,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30334 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done))
def c30344 : Cut := ⟨30344,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-12712669514997008,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f30344 : AnnotatedLeaf := [⟨⟨1577653825313991,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5125126212916682,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12898533444805091,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨52456280554892170,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30344 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,1) .done .done))) .done) .done)
def c30365 : Cut := ⟨30365,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(0,3537118876014220),(16318180760227669,21757574346970226),(-12159957504536605,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f30365 : AnnotatedLeaf := [⟨⟨1300646920958544,[0, 9, 6, 2, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16656689882423408,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10410631424568261,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43689625809977722,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t30365 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (2,0) .done .done) (.branch (0,1) .done .done))) .done)
def cuts : List Cut := [c29864,c29885,c29963,c30072,c30312,c30334,c30344,c30365]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29864,t29864,c29864.box),(f29885,t29885,c29885.box),(f29963,t29963,c29963.box),(f30072,t30072,c30072.box),(f30312,t30312,c30312.box),(f30334,t30334,c30334.box),(f30344,t30344,c30344.box),(f30365,t30365,c30365.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29864 : FifthStrict.CornerKernel.rawCheck f29864 t29864 c29864.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29864 : StrictCut c29864 := physical c29864 f29864 t29864 check29864
theorem check29885 : FifthStrict.CornerKernel.rawCheck f29885 t29885 c29885.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29885 : StrictCut c29885 := physical c29885 f29885 t29885 check29885
theorem check29963 : FifthStrict.CornerKernel.rawCheck f29963 t29963 c29963.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29963 : StrictCut c29963 := physical c29963 f29963 t29963 check29963
theorem check30072 : FifthStrict.CornerKernel.rawCheck f30072 t30072 c30072.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30072 : StrictCut c30072 := physical c30072 f30072 t30072 check30072
theorem check30312 : FifthStrict.CornerKernel.rawCheck f30312 t30312 c30312.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30312 : StrictCut c30312 := physical c30312 f30312 t30312 check30312
theorem check30334 : FifthStrict.CornerKernel.rawCheck f30334 t30334 c30334.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30334 : StrictCut c30334 := physical c30334 f30334 t30334 check30334
theorem check30344 : FifthStrict.CornerKernel.rawCheck f30344 t30344 c30344.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30344 : StrictCut c30344 := physical c30344 f30344 t30344 check30344
theorem check30365 : FifthStrict.CornerKernel.rawCheck f30365 t30365 c30365.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30365 : StrictCut c30365 := physical c30365 f30365 t30365 check30365
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29864
  · exact area29885
  · exact area29963
  · exact area30072
  · exact area30312
  · exact area30334
  · exact area30344
  · exact area30365
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0851
