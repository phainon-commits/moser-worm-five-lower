import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0489
def c18386 : Cut := ⟨18386,[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f18386 : AnnotatedLeaf := [⟨⟨24052660238257968,[4, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29522498230539143,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18482435569130824,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t18386 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done .done) .done))
def c18530 : Cut := ⟨18530,[(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18530 : AnnotatedLeaf := [⟨⟨18344164107816256,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18772163662374614,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34941266267737065,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18530 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c18616 : Cut := ⟨18616,[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f18616 : AnnotatedLeaf := [⟨⟨17013627335262162,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5864647386680099,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49179319315985674,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18616 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c18618 : Cut := ⟨18618,[(56593902016227524,61310060517579817),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f18618 : AnnotatedLeaf := [⟨⟨36659914825439446,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4157444313099515,[0, 9, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31240234899388974,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩]
def t18618 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c18880 : Cut := ⟨18880,[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12540848182013569),(16318180760227669,21757574346970226),(12916323731298582,16552391719856969),(5439393586742556,8159090380113834),(0,4305441243766194)]⟩
def f18880 : AnnotatedLeaf := [⟨⟨5737709287871004,[0, 9, 6, 10, 3, 8, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14376971010296884,[0, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨51942913739760046,[0, 2, 10, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t18880 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)
def c18956 : Cut := ⟨18956,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f18956 : AnnotatedLeaf := [⟨⟨31458854829453880,[2, 3, 11, 7, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨283037329464586,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨40315701879009469,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t18956 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done))
def c19066 : Cut := ⟨19066,[(61310060517579817,66026219018932111),(113187804032455044,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f19066 : AnnotatedLeaf := [⟨⟨2596443071402936,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨13153399700866828,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨56307751265658170,[4, 9, 2, 10, 1, 11, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19066 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c19316 : Cut := ⟨19316,[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19316 : AnnotatedLeaf := [⟨⟨20926994562956705,[2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4053230945664567,[9, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨47077368529306662,[2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19316 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c18386,c18530,c18616,c18618,c18880,c18956,c19066,c19316]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18386,t18386,c18386.box),(f18530,t18530,c18530.box),(f18616,t18616,c18616.box),(f18618,t18618,c18618.box),(f18880,t18880,c18880.box),(f18956,t18956,c18956.box),(f19066,t19066,c19066.box),(f19316,t19316,c19316.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18386 : FifthStrict.CornerKernel.rawCheck f18386 t18386 c18386.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18386 : StrictCut c18386 := physical c18386 f18386 t18386 check18386
theorem check18530 : FifthStrict.CornerKernel.rawCheck f18530 t18530 c18530.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18530 : StrictCut c18530 := physical c18530 f18530 t18530 check18530
theorem check18616 : FifthStrict.CornerKernel.rawCheck f18616 t18616 c18616.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18616 : StrictCut c18616 := physical c18616 f18616 t18616 check18616
theorem check18618 : FifthStrict.CornerKernel.rawCheck f18618 t18618 c18618.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18618 : StrictCut c18618 := physical c18618 f18618 t18618 check18618
theorem check18880 : FifthStrict.CornerKernel.rawCheck f18880 t18880 c18880.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18880 : StrictCut c18880 := physical c18880 f18880 t18880 check18880
theorem check18956 : FifthStrict.CornerKernel.rawCheck f18956 t18956 c18956.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18956 : StrictCut c18956 := physical c18956 f18956 t18956 check18956
theorem check19066 : FifthStrict.CornerKernel.rawCheck f19066 t19066 c19066.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19066 : StrictCut c19066 := physical c19066 f19066 t19066 check19066
theorem check19316 : FifthStrict.CornerKernel.rawCheck f19316 t19316 c19316.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19316 : StrictCut c19316 := physical c19316 f19316 t19316 check19316
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18386
  · exact area18530
  · exact area18616
  · exact area18618
  · exact area18880
  · exact area18956
  · exact area19066
  · exact area19316
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0489
