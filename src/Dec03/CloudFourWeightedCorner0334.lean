import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0334
def c17766 : Cut := ⟨17766,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17766 : AnnotatedLeaf := [⟨⟨18774222203721089,[2, 7, 1, 11, 3, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨16303973020296023,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨19692394478471174,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17287004335439647,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17766 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c17886 : Cut := ⟨17886,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17886 : AnnotatedLeaf := [⟨⟨15480387707340188,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15540320386142204,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨12326781631046731,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28710104313398810,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17886 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c18358 : Cut := ⟨18358,[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,15069044353181679),(-6119317785085377,-5439393586742557),(0,2152720621883097)]⟩
def f18358 : AnnotatedLeaf := [⟨⟨24717150438548202,[9, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15925657465057192,[2, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16386708252733679,[9, 7, 10, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨15028077881588860,[4, 12, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t18358 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) .done)
def c18364 : Cut := ⟨18364,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18364 : AnnotatedLeaf := [⟨⟨17383059575633462,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10312424870952966,[0, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22420608573935938,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21941501017405568,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t18364 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c18369 : Cut := ⟨18369,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,11481719003534310),(-10313627213654658,-5439393586742557),(11839963420357033,12378143575827807),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18369 : AnnotatedLeaf := [⟨⟨21164081319999976,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19330818603572476,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1913599439709672,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29649094674645809,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t18369 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c18427 : Cut := ⟨18427,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f18427 : AnnotatedLeaf := [⟨⟨39220297938105499,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3221348147399407,[5, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨27106736793046880,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2509211159376149,[0, 9, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18427 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c18461 : Cut := ⟨18461,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18461 : AnnotatedLeaf := [⟨⟨9478086615101509,[0, 9, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28148323495002545,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4011132084970310,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30420051842853570,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18461 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done .done) .done)
def c18474 : Cut := ⟨18474,[(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(0,14148475504056880),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f18474 : AnnotatedLeaf := [⟨⟨921338198123073,[0, 2, 7, 11, 5]⟩,.terminal⟩,⟨⟨1069646561859493,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40144611178116592,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨29921998099828776,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t18474 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c17766,c17886,c18358,c18364,c18369,c18427,c18461,c18474]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17766,t17766,c17766.box),(f17886,t17886,c17886.box),(f18358,t18358,c18358.box),(f18364,t18364,c18364.box),(f18369,t18369,c18369.box),(f18427,t18427,c18427.box),(f18461,t18461,c18461.box),(f18474,t18474,c18474.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17766 : FifthStrict.CornerKernel.rawCheck f17766 t17766 c17766.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17766 : StrictCut c17766 := physical c17766 f17766 t17766 check17766
theorem check17886 : FifthStrict.CornerKernel.rawCheck f17886 t17886 c17886.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17886 : StrictCut c17886 := physical c17886 f17886 t17886 check17886
theorem check18358 : FifthStrict.CornerKernel.rawCheck f18358 t18358 c18358.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18358 : StrictCut c18358 := physical c18358 f18358 t18358 check18358
theorem check18364 : FifthStrict.CornerKernel.rawCheck f18364 t18364 c18364.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18364 : StrictCut c18364 := physical c18364 f18364 t18364 check18364
theorem check18369 : FifthStrict.CornerKernel.rawCheck f18369 t18369 c18369.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18369 : StrictCut c18369 := physical c18369 f18369 t18369 check18369
theorem check18427 : FifthStrict.CornerKernel.rawCheck f18427 t18427 c18427.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18427 : StrictCut c18427 := physical c18427 f18427 t18427 check18427
theorem check18461 : FifthStrict.CornerKernel.rawCheck f18461 t18461 c18461.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18461 : StrictCut c18461 := physical c18461 f18461 t18461 check18461
theorem check18474 : FifthStrict.CornerKernel.rawCheck f18474 t18474 c18474.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18474 : StrictCut c18474 := physical c18474 f18474 t18474 check18474
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17766
  · exact area17886
  · exact area18358
  · exact area18364
  · exact area18369
  · exact area18427
  · exact area18461
  · exact area18474
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0334
