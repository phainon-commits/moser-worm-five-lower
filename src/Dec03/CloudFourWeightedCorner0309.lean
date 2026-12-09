import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0309
def c5823 : Cut := ⟨5823,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5823 : AnnotatedLeaf := [⟨⟨8667252206599536,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨890445016967448,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨43853374790563500,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18646522023797449,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5823 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def c5857 : Cut := ⟨5857,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5857 : AnnotatedLeaf := [⟨⟨6886873846753028,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9155076200358521,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21425581354921066,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34590062635895319,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t5857 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c5894 : Cut := ⟨5894,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5894 : AnnotatedLeaf := [⟨⟨8271825855080459,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8601108163131519,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31969617718911569,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23215042300804387,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t5894 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done .done) .done)
def c5948 : Cut := ⟨5948,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5948 : AnnotatedLeaf := [⟨⟨24883357259976988,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18327370364949776,[9, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15689989140588477,[9, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13156877272412693,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t5948 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c6102 : Cut := ⟨6102,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6102 : AnnotatedLeaf := [⟨⟨28747978750283972,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4840412026056113,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22452980641809651,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16016222619778198,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6102 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c6108 : Cut := ⟨6108,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8553555627443635,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6108 : AnnotatedLeaf := [⟨⟨2076418619383553,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7680162031298944,[0, 9, 6, 2, 1, 11, 3, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17867846405633359,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44433166981612079,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6108 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c6114 : Cut := ⟨6114,[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f6114 : AnnotatedLeaf := [⟨⟨9587486481460611,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29678594074487715,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22352456046728693,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10439057435250914,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t6114 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c6251 : Cut := ⟨6251,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6251 : AnnotatedLeaf := [⟨⟨4333059770972487,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18266121067995688,[5, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨18024947326928519,[9, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31433465872031240,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t6251 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c5823,c5857,c5894,c5948,c6102,c6108,c6114,c6251]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5823,t5823,c5823.box),(f5857,t5857,c5857.box),(f5894,t5894,c5894.box),(f5948,t5948,c5948.box),(f6102,t6102,c6102.box),(f6108,t6108,c6108.box),(f6114,t6114,c6114.box),(f6251,t6251,c6251.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5823 : FifthStrict.CornerKernel.rawCheck f5823 t5823 c5823.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5823 : StrictCut c5823 := physical c5823 f5823 t5823 check5823
theorem check5857 : FifthStrict.CornerKernel.rawCheck f5857 t5857 c5857.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5857 : StrictCut c5857 := physical c5857 f5857 t5857 check5857
theorem check5894 : FifthStrict.CornerKernel.rawCheck f5894 t5894 c5894.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5894 : StrictCut c5894 := physical c5894 f5894 t5894 check5894
theorem check5948 : FifthStrict.CornerKernel.rawCheck f5948 t5948 c5948.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5948 : StrictCut c5948 := physical c5948 f5948 t5948 check5948
theorem check6102 : FifthStrict.CornerKernel.rawCheck f6102 t6102 c6102.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6102 : StrictCut c6102 := physical c6102 f6102 t6102 check6102
theorem check6108 : FifthStrict.CornerKernel.rawCheck f6108 t6108 c6108.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6108 : StrictCut c6108 := physical c6108 f6108 t6108 check6108
theorem check6114 : FifthStrict.CornerKernel.rawCheck f6114 t6114 c6114.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6114 : StrictCut c6114 := physical c6114 f6114 t6114 check6114
theorem check6251 : FifthStrict.CornerKernel.rawCheck f6251 t6251 c6251.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6251 : StrictCut c6251 := physical c6251 f6251 t6251 check6251
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5823
  · exact area5857
  · exact area5894
  · exact area5948
  · exact area6102
  · exact area6108
  · exact area6114
  · exact area6251
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0309
