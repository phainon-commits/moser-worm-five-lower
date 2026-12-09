import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0755
def c29572 : Cut := ⟨29572,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f29572 : AnnotatedLeaf := [⟨⟨23215618401268720,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9978192051763887,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14691572592369033,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18663595494243984,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5508615498282309,[0, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t29572 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done)
def c29771 : Cut := ⟨29771,[(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8438755630350229,-6458161865649292),(7479166181771014,8159090380113834),(-11839963420357035,-10763603109415486),(3399620991714097,3739583090885507),(-2152720621883098,-1614540466412324)]⟩
def f29771 : AnnotatedLeaf := [⟨⟨18135502321074609,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14669197916786722,[0, 9, 6, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24292640345038725,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10263664207331015,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4696589247696863,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29771 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done)
def c29952 : Cut := ⟨29952,[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(0,14148475504056880),(-15638256561884852,-14958332363542032),(-10758502872909481,-8610882487532389),(-16998104958570491,-16318180760227671),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f29952 : AnnotatedLeaf := [⟨⟨9786082470833505,[0, 6, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8647710403269232,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13106941071514033,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5742305337391525,[0, 6, 2, 7, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34774554754919638,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t29952 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)))
def c30124 : Cut := ⟨30124,[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30124 : AnnotatedLeaf := [⟨⟨2932573372903391,[9, 6, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨32536767477143787,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨638136432307554,[0, 2, 6, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18998848350421838,[9, 6, 1, 11, 7, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16951268405151363,[9, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30124 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)
def c30206 : Cut := ⟨30206,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30206 : AnnotatedLeaf := [⟨⟨17946181296975901,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨733556755657241,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17762702846716976,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29540035031315342,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6075118107262473,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30206 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done)))
def c30274 : Cut := ⟨30274,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30274 : AnnotatedLeaf := [⟨⟨13128122040993511,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10352112309939186,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12329349343679461,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17053754984402785,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19194255358912990,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t30274 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))))
def c30288 : Cut := ⟨30288,[(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,679924198342819),(-3229080932824647,-2152720621883098)]⟩
def f30288 : AnnotatedLeaf := [⟨⟨11759515944472487,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨19956373655176639,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9868289737279646,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13804816635985949,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16668598065013212,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30288 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)))
def c30384 : Cut := ⟨30384,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]⟩
def f30384 : AnnotatedLeaf := [⟨⟨11825011109306193,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15701621037706050,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2127027117634587,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16221628988536399,[0, 6, 2, 7, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26182305784744705,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30384 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,1) .done (.branch (2,0) .done .done)) .done) .done)
def cuts : List Cut := [c29572,c29771,c29952,c30124,c30206,c30274,c30288,c30384]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29572,t29572,c29572.box),(f29771,t29771,c29771.box),(f29952,t29952,c29952.box),(f30124,t30124,c30124.box),(f30206,t30206,c30206.box),(f30274,t30274,c30274.box),(f30288,t30288,c30288.box),(f30384,t30384,c30384.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29572 : FifthStrict.CornerKernel.rawCheck f29572 t29572 c29572.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29572 : StrictCut c29572 := physical c29572 f29572 t29572 check29572
theorem check29771 : FifthStrict.CornerKernel.rawCheck f29771 t29771 c29771.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29771 : StrictCut c29771 := physical c29771 f29771 t29771 check29771
theorem check29952 : FifthStrict.CornerKernel.rawCheck f29952 t29952 c29952.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29952 : StrictCut c29952 := physical c29952 f29952 t29952 check29952
theorem check30124 : FifthStrict.CornerKernel.rawCheck f30124 t30124 c30124.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30124 : StrictCut c30124 := physical c30124 f30124 t30124 check30124
theorem check30206 : FifthStrict.CornerKernel.rawCheck f30206 t30206 c30206.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30206 : StrictCut c30206 := physical c30206 f30206 t30206 check30206
theorem check30274 : FifthStrict.CornerKernel.rawCheck f30274 t30274 c30274.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30274 : StrictCut c30274 := physical c30274 f30274 t30274 check30274
theorem check30288 : FifthStrict.CornerKernel.rawCheck f30288 t30288 c30288.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30288 : StrictCut c30288 := physical c30288 f30288 t30288 check30288
theorem check30384 : FifthStrict.CornerKernel.rawCheck f30384 t30384 c30384.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30384 : StrictCut c30384 := physical c30384 f30384 t30384 check30384
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29572
  · exact area29771
  · exact area29952
  · exact area30124
  · exact area30206
  · exact area30274
  · exact area30288
  · exact area30384
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0755
