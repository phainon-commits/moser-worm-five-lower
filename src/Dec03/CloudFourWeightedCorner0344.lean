import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0344
def c25829 : Cut := ⟨25829,[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f25829 : AnnotatedLeaf := [⟨⟨36826531222232744,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16871603114450098,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5092622828560897,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13266836872684195,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t25829 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c25924 : Cut := ⟨25924,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f25924 : AnnotatedLeaf := [⟨⟨10486550173622299,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1453377894192351,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21046589581634361,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39071076388478923,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩]
def t25924 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def c25942 : Cut := ⟨25942,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f25942 : AnnotatedLeaf := [⟨⟨12738703936461615,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33481476723762073,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4556457335918287,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21280956041785959,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25942 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c25975 : Cut := ⟨25975,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-16525777247499060,-12916323731298583),(-10878787173485114,-5439393586742557),(-16427408543574123,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f25975 : AnnotatedLeaf := [⟨⟨627414262314711,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8628479888745172,[0, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46081098000352855,[0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16720601886515196,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25975 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c26012 : Cut := ⟨26012,[(68384298269608258,70742377520284405),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26012 : AnnotatedLeaf := [⟨⟨20516835459875822,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20732040508501676,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21414641304189433,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9394076765361003,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26012 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c26054 : Cut := ⟨26054,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(2719696793371278,5439393586742556),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26054 : AnnotatedLeaf := [⟨⟨42540893705520272,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨868933014900959,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨5009957708162240,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23637809609344463,[0, 6, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t26054 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
def c26144 : Cut := ⟨26144,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f26144 : AnnotatedLeaf := [⟨⟨5483518048968163,[0, 8, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5354496837302047,[0, 5, 10, 1, 7, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10672776735243315,[0, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨50546802416414408,[0, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26144 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c26168 : Cut := ⟨26168,[(16506554754733027,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26168 : AnnotatedLeaf := [⟨⟨34057125353499213,[8, 0, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26661441731488019,[0, 2, 6, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8989813991085055,[8, 9, 2, 6, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2349212961855647,[0, 2, 10, 1, 11, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t26168 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c25829,c25924,c25942,c25975,c26012,c26054,c26144,c26168]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25829,t25829,c25829.box),(f25924,t25924,c25924.box),(f25942,t25942,c25942.box),(f25975,t25975,c25975.box),(f26012,t26012,c26012.box),(f26054,t26054,c26054.box),(f26144,t26144,c26144.box),(f26168,t26168,c26168.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25829 : FifthStrict.CornerKernel.rawCheck f25829 t25829 c25829.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25829 : StrictCut c25829 := physical c25829 f25829 t25829 check25829
theorem check25924 : FifthStrict.CornerKernel.rawCheck f25924 t25924 c25924.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25924 : StrictCut c25924 := physical c25924 f25924 t25924 check25924
theorem check25942 : FifthStrict.CornerKernel.rawCheck f25942 t25942 c25942.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25942 : StrictCut c25942 := physical c25942 f25942 t25942 check25942
theorem check25975 : FifthStrict.CornerKernel.rawCheck f25975 t25975 c25975.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25975 : StrictCut c25975 := physical c25975 f25975 t25975 check25975
theorem check26012 : FifthStrict.CornerKernel.rawCheck f26012 t26012 c26012.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26012 : StrictCut c26012 := physical c26012 f26012 t26012 check26012
theorem check26054 : FifthStrict.CornerKernel.rawCheck f26054 t26054 c26054.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26054 : StrictCut c26054 := physical c26054 f26054 t26054 check26054
theorem check26144 : FifthStrict.CornerKernel.rawCheck f26144 t26144 c26144.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26144 : StrictCut c26144 := physical c26144 f26144 t26144 check26144
theorem check26168 : FifthStrict.CornerKernel.rawCheck f26168 t26168 c26168.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26168 : StrictCut c26168 := physical c26168 f26168 t26168 check26168
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25829
  · exact area25924
  · exact area25942
  · exact area25975
  · exact area26012
  · exact area26054
  · exact area26144
  · exact area26168
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0344
