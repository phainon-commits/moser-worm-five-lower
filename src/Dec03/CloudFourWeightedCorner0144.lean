import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0144
def c5263 : Cut := ⟨5263,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9235949689894096),(-5439393586742557,-2719696793371279),(-2152720621883098,-403601789965838)]⟩
def f5263 : AnnotatedLeaf := [⟨⟨2008535896220458,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨820978901420522,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14499111499995822,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35056169128018588,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19672798612272543,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5263 : CornerProof.Search := (.branch (1,0) .done .done)
def c5323 : Cut := ⟨5323,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5323 : AnnotatedLeaf := [⟨⟨26338470659868366,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3565339568900081,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5575383992860259,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨11047811230668000,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25530588585631228,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5323 : CornerProof.Search := (.branch (2,1) .done .done)
def c5325 : Cut := ⟨5325,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-6799241983428197),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5325 : AnnotatedLeaf := [⟨⟨961709544163685,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨19163482279524482,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8958733524205130,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1364907234738961,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨41608761455295675,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5325 : CornerProof.Search := (.branch (1,1) .done .done)
def c5448 : Cut := ⟨5448,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5448 : AnnotatedLeaf := [⟨⟨11390782092294880,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13310124378128445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14833288968306077,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17896767063391684,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14626631535806847,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5448 : CornerProof.Search := (.branch (1,1) .done .done)
def c5524 : Cut := ⟨5524,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5524 : AnnotatedLeaf := [⟨⟨15651946549988935,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19631973897639996,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4448066424912533,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2843476103430532,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29482131061955938,[0, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5524 : CornerProof.Search := (.branch (2,3) .done .done)
def c5829 : Cut := ⟨5829,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5829 : AnnotatedLeaf := [⟨⟨4652097070085362,[2, 7, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19508558766661009,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15959220811496149,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16146810651898096,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15790906737787318,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5829 : CornerProof.Search := (.branch (2,0) .done .done)
def c5947 : Cut := ⟨5947,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5947 : AnnotatedLeaf := [⟨⟨19273478360102050,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6038930927651814,[2, 1, 12, 9, 6]⟩,.terminal⟩,⟨⟨20133110324879782,[9, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26045939237986124,[2, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨566135187308164,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t5947 : CornerProof.Search := (.branch (1,0) .done .done)
def c6092 : Cut := ⟨6092,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8212757074713433,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6092 : AnnotatedLeaf := [⟨⟨16011808731855405,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11069838444531860,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5624798136490115,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33581075129105385,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5770073595945169,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6092 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c5263,c5323,c5325,c5448,c5524,c5829,c5947,c6092]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5263,t5263,c5263.box),(f5323,t5323,c5323.box),(f5325,t5325,c5325.box),(f5448,t5448,c5448.box),(f5524,t5524,c5524.box),(f5829,t5829,c5829.box),(f5947,t5947,c5947.box),(f6092,t6092,c6092.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5263 : FifthStrict.CornerKernel.rawCheck f5263 t5263 c5263.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5263 : StrictCut c5263 := physical c5263 f5263 t5263 check5263
theorem check5323 : FifthStrict.CornerKernel.rawCheck f5323 t5323 c5323.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5323 : StrictCut c5323 := physical c5323 f5323 t5323 check5323
theorem check5325 : FifthStrict.CornerKernel.rawCheck f5325 t5325 c5325.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5325 : StrictCut c5325 := physical c5325 f5325 t5325 check5325
theorem check5448 : FifthStrict.CornerKernel.rawCheck f5448 t5448 c5448.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5448 : StrictCut c5448 := physical c5448 f5448 t5448 check5448
theorem check5524 : FifthStrict.CornerKernel.rawCheck f5524 t5524 c5524.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5524 : StrictCut c5524 := physical c5524 f5524 t5524 check5524
theorem check5829 : FifthStrict.CornerKernel.rawCheck f5829 t5829 c5829.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5829 : StrictCut c5829 := physical c5829 f5829 t5829 check5829
theorem check5947 : FifthStrict.CornerKernel.rawCheck f5947 t5947 c5947.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5947 : StrictCut c5947 := physical c5947 f5947 t5947 check5947
theorem check6092 : FifthStrict.CornerKernel.rawCheck f6092 t6092 c6092.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6092 : StrictCut c6092 := physical c6092 f6092 t6092 check6092
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5263
  · exact area5323
  · exact area5325
  · exact area5448
  · exact area5524
  · exact area5829
  · exact area5947
  · exact area6092
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0144
