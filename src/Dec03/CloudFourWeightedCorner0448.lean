import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0448
def c5173 : Cut := ⟨5173,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5173 : AnnotatedLeaf := [⟨⟨18262221364797829,[0, 9, 7, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨53795372673130106,[0, 7, 2, 3, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t5173 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,1) .done .done)) .done)
def c5505 : Cut := ⟨5505,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f5505 : AnnotatedLeaf := [⟨⟨35550135931765363,[0, 9, 2, 10, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36507458106162572,[0, 6, 2, 7, 10, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t5505 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) .done .done)))
def c5891 : Cut := ⟨5891,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f5891 : AnnotatedLeaf := [⟨⟨38288957819400624,[9, 6, 2, 7, 1, 3, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨33768636218527311,[12, 0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩]
def t5891 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def c6740 : Cut := ⟨6740,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6740 : AnnotatedLeaf := [⟨⟨71438757655722687,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨618836382205248,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t6740 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)
def c6746 : Cut := ⟨6746,[(67794778456939221,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6746 : AnnotatedLeaf := [⟨⟨11716515935518324,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨60341078102409611,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6746 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (1,0) .done .done)))
def c6838 : Cut := ⟨6838,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6838 : AnnotatedLeaf := [⟨⟨9893760655620172,[0, 9, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨62163833382307763,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6838 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
def c6958 : Cut := ⟨6958,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6958 : AnnotatedLeaf := [⟨⟨44465590593086137,[0, 9, 7, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨27592003444841798,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t6958 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)
def c7090 : Cut := ⟨7090,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7090 : AnnotatedLeaf := [⟨⟨50610900146816145,[8, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21446693891111790,[4, 9, 2, 6, 10, 1]⟩,.terminal⟩]
def t7090 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c5173,c5505,c5891,c6740,c6746,c6838,c6958,c7090]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5173,t5173,c5173.box),(f5505,t5505,c5505.box),(f5891,t5891,c5891.box),(f6740,t6740,c6740.box),(f6746,t6746,c6746.box),(f6838,t6838,c6838.box),(f6958,t6958,c6958.box),(f7090,t7090,c7090.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5173 : FifthStrict.CornerKernel.rawCheck f5173 t5173 c5173.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5173 : StrictCut c5173 := physical c5173 f5173 t5173 check5173
theorem check5505 : FifthStrict.CornerKernel.rawCheck f5505 t5505 c5505.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5505 : StrictCut c5505 := physical c5505 f5505 t5505 check5505
theorem check5891 : FifthStrict.CornerKernel.rawCheck f5891 t5891 c5891.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5891 : StrictCut c5891 := physical c5891 f5891 t5891 check5891
theorem check6740 : FifthStrict.CornerKernel.rawCheck f6740 t6740 c6740.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6740 : StrictCut c6740 := physical c6740 f6740 t6740 check6740
theorem check6746 : FifthStrict.CornerKernel.rawCheck f6746 t6746 c6746.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6746 : StrictCut c6746 := physical c6746 f6746 t6746 check6746
theorem check6838 : FifthStrict.CornerKernel.rawCheck f6838 t6838 c6838.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6838 : StrictCut c6838 := physical c6838 f6838 t6838 check6838
theorem check6958 : FifthStrict.CornerKernel.rawCheck f6958 t6958 c6958.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6958 : StrictCut c6958 := physical c6958 f6958 t6958 check6958
theorem check7090 : FifthStrict.CornerKernel.rawCheck f7090 t7090 c7090.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7090 : StrictCut c7090 := physical c7090 f7090 t7090 check7090
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5173
  · exact area5505
  · exact area5891
  · exact area6740
  · exact area6746
  · exact area6838
  · exact area6958
  · exact area7090
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0448
