import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0515
def c5014 : Cut := ⟨5014,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5014 : AnnotatedLeaf := [⟨⟨2791769234065347,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9261342723236810,[0, 9, 6, 2, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨437458123019610,[6, 2, 7, 1, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨59567023957606167,[6, 2, 7, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5014 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done))
def c5161 : Cut := ⟨5161,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f5161 : AnnotatedLeaf := [⟨⟨15722018581301129,[0, 6, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11918839956715119,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4636685747523814,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨39780049752387872,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t5161 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)
def c5346 : Cut := ⟨5346,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5346 : AnnotatedLeaf := [⟨⟨22679946259736084,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15219575029807939,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14116754018516980,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨20041318729866932,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5346 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c5359 : Cut := ⟨5359,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5359 : AnnotatedLeaf := [⟨⟨912153880380849,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨28473948692131721,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6219038883949615,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨36452452581465749,[6, 2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t5359 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
def c5530 : Cut := ⟨5530,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5530 : AnnotatedLeaf := [⟨⟨8311248284859482,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨2931786362793095,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨17242675241406130,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨43571884148869228,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5530 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (2,0) .done .done)))
def c5710 : Cut := ⟨5710,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5710 : AnnotatedLeaf := [⟨⟨4022935847483731,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10402124758174463,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46688297776327622,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10944235655942118,[2, 7, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t5710 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (1,1) .done .done) .done))
def c6182 : Cut := ⟨6182,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6182 : AnnotatedLeaf := [⟨⟨19461857231158712,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1353011680249711,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5092935414403834,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨46149789712115677,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6182 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c6210 : Cut := ⟨6210,[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,12916323731298582),(-10878787173485114,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f6210 : AnnotatedLeaf := [⟨⟨432174571989090,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11168716246527391,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21666032473228069,[4, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38790670746183385,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t6210 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) .done .done)))
def cuts : List Cut := [c5014,c5161,c5346,c5359,c5530,c5710,c6182,c6210]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5014,t5014,c5014.box),(f5161,t5161,c5161.box),(f5346,t5346,c5346.box),(f5359,t5359,c5359.box),(f5530,t5530,c5530.box),(f5710,t5710,c5710.box),(f6182,t6182,c6182.box),(f6210,t6210,c6210.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5014 : FifthStrict.CornerKernel.rawCheck f5014 t5014 c5014.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5014 : StrictCut c5014 := physical c5014 f5014 t5014 check5014
theorem check5161 : FifthStrict.CornerKernel.rawCheck f5161 t5161 c5161.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5161 : StrictCut c5161 := physical c5161 f5161 t5161 check5161
theorem check5346 : FifthStrict.CornerKernel.rawCheck f5346 t5346 c5346.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5346 : StrictCut c5346 := physical c5346 f5346 t5346 check5346
theorem check5359 : FifthStrict.CornerKernel.rawCheck f5359 t5359 c5359.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5359 : StrictCut c5359 := physical c5359 f5359 t5359 check5359
theorem check5530 : FifthStrict.CornerKernel.rawCheck f5530 t5530 c5530.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5530 : StrictCut c5530 := physical c5530 f5530 t5530 check5530
theorem check5710 : FifthStrict.CornerKernel.rawCheck f5710 t5710 c5710.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5710 : StrictCut c5710 := physical c5710 f5710 t5710 check5710
theorem check6182 : FifthStrict.CornerKernel.rawCheck f6182 t6182 c6182.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6182 : StrictCut c6182 := physical c6182 f6182 t6182 check6182
theorem check6210 : FifthStrict.CornerKernel.rawCheck f6210 t6210 c6210.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6210 : StrictCut c6210 := physical c6210 f6210 t6210 check6210
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5014
  · exact area5161
  · exact area5346
  · exact area5359
  · exact area5530
  · exact area5710
  · exact area6182
  · exact area6210
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0515
