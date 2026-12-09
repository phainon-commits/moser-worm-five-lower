import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0653
def c16303 : Cut := ⟨16303,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12549494372722180,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-5411245008207580),(1359848396685639,2719696793371278),(-4305441243766195,-668525137325982)]⟩
def f16303 : AnnotatedLeaf := [⟨⟨33244938126248685,[4, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38812655911679250,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16303 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done))
def c16511 : Cut := ⟨16511,[(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]⟩
def f16511 : AnnotatedLeaf := [⟨⟨64222374368495318,[0, 7, 2, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7835219669432617,[0, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t16511 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,0) .done .done) .done)))
def c16750 : Cut := ⟨16750,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16750 : AnnotatedLeaf := [⟨⟨28604528005282740,[6, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨43453066032645195,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16750 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c16929 : Cut := ⟨16929,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16929 : AnnotatedLeaf := [⟨⟨31619957811496959,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨40437636226430976,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16929 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done)
def c16951 : Cut := ⟨16951,[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12073591434050566),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f16951 : AnnotatedLeaf := [⟨⟨34228806462404654,[7, 0, 9, 2, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨37828787575523281,[4, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t16951 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)
def c16991 : Cut := ⟨16991,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f16991 : AnnotatedLeaf := [⟨⟨37241606598782053,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨34815987439145882,[0, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t16991 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)
def c17010 : Cut := ⟨17010,[(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17010 : AnnotatedLeaf := [⟨⟨37105123462836318,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34952470575091617,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t17010 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))
def c17268 : Cut := ⟨17268,[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f17268 : AnnotatedLeaf := [⟨⟨31831197818953283,[4, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨40226396218974652,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t17268 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) .done)
def cuts : List Cut := [c16303,c16511,c16750,c16929,c16951,c16991,c17010,c17268]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16303,t16303,c16303.box),(f16511,t16511,c16511.box),(f16750,t16750,c16750.box),(f16929,t16929,c16929.box),(f16951,t16951,c16951.box),(f16991,t16991,c16991.box),(f17010,t17010,c17010.box),(f17268,t17268,c17268.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16303 : FifthStrict.CornerKernel.rawCheck f16303 t16303 c16303.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16303 : StrictCut c16303 := physical c16303 f16303 t16303 check16303
theorem check16511 : FifthStrict.CornerKernel.rawCheck f16511 t16511 c16511.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16511 : StrictCut c16511 := physical c16511 f16511 t16511 check16511
theorem check16750 : FifthStrict.CornerKernel.rawCheck f16750 t16750 c16750.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16750 : StrictCut c16750 := physical c16750 f16750 t16750 check16750
theorem check16929 : FifthStrict.CornerKernel.rawCheck f16929 t16929 c16929.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16929 : StrictCut c16929 := physical c16929 f16929 t16929 check16929
theorem check16951 : FifthStrict.CornerKernel.rawCheck f16951 t16951 c16951.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16951 : StrictCut c16951 := physical c16951 f16951 t16951 check16951
theorem check16991 : FifthStrict.CornerKernel.rawCheck f16991 t16991 c16991.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16991 : StrictCut c16991 := physical c16991 f16991 t16991 check16991
theorem check17010 : FifthStrict.CornerKernel.rawCheck f17010 t17010 c17010.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17010 : StrictCut c17010 := physical c17010 f17010 t17010 check17010
theorem check17268 : FifthStrict.CornerKernel.rawCheck f17268 t17268 c17268.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17268 : StrictCut c17268 := physical c17268 f17268 t17268 check17268
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16303
  · exact area16511
  · exact area16750
  · exact area16929
  · exact area16951
  · exact area16991
  · exact area17010
  · exact area17268
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0653
