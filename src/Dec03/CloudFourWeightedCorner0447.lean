import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0447
def c3943 : Cut := ⟨3943,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3943 : AnnotatedLeaf := [⟨⟨52030519561151508,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20027074476776427,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3943 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def c3947 : Cut := ⟨3947,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3947 : AnnotatedLeaf := [⟨⟨48738782100352686,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23318811937575249,[0, 9, 6, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3947 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def c4034 : Cut := ⟨4034,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4034 : AnnotatedLeaf := [⟨⟨442411001308349,[0, 6, 2, 7, 10, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨71615183036619586,[0, 9, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t4034 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c4236 : Cut := ⟨4236,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4236 : AnnotatedLeaf := [⟨⟨52387429038987085,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19670164998940850,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t4236 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) .done .done)))
def c4522 : Cut := ⟨4522,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4522 : AnnotatedLeaf := [⟨⟨43526665947425911,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨28530928090502024,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4522 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (1,1) .done .done) .done))
def c4732 : Cut := ⟨4732,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]⟩
def f4732 : AnnotatedLeaf := [⟨⟨30964680967238008,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨41092913070689927,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4732 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
def c5056 : Cut := ⟨5056,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8476337448664694,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,1359848396685639),(0,2152720621883097)]⟩
def f5056 : AnnotatedLeaf := [⟨⟨16794057253762272,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨55263536784165663,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t5056 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c5076 : Cut := ⟨5076,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5076 : AnnotatedLeaf := [⟨⟨3848308731880707,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨68209285306047228,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t5076 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))
def cuts : List Cut := [c3943,c3947,c4034,c4236,c4522,c4732,c5056,c5076]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3943,t3943,c3943.box),(f3947,t3947,c3947.box),(f4034,t4034,c4034.box),(f4236,t4236,c4236.box),(f4522,t4522,c4522.box),(f4732,t4732,c4732.box),(f5056,t5056,c5056.box),(f5076,t5076,c5076.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3943 : FifthStrict.CornerKernel.rawCheck f3943 t3943 c3943.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3943 : StrictCut c3943 := physical c3943 f3943 t3943 check3943
theorem check3947 : FifthStrict.CornerKernel.rawCheck f3947 t3947 c3947.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3947 : StrictCut c3947 := physical c3947 f3947 t3947 check3947
theorem check4034 : FifthStrict.CornerKernel.rawCheck f4034 t4034 c4034.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4034 : StrictCut c4034 := physical c4034 f4034 t4034 check4034
theorem check4236 : FifthStrict.CornerKernel.rawCheck f4236 t4236 c4236.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4236 : StrictCut c4236 := physical c4236 f4236 t4236 check4236
theorem check4522 : FifthStrict.CornerKernel.rawCheck f4522 t4522 c4522.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4522 : StrictCut c4522 := physical c4522 f4522 t4522 check4522
theorem check4732 : FifthStrict.CornerKernel.rawCheck f4732 t4732 c4732.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4732 : StrictCut c4732 := physical c4732 f4732 t4732 check4732
theorem check5056 : FifthStrict.CornerKernel.rawCheck f5056 t5056 c5056.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5056 : StrictCut c5056 := physical c5056 f5056 t5056 check5056
theorem check5076 : FifthStrict.CornerKernel.rawCheck f5076 t5076 c5076.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5076 : StrictCut c5076 := physical c5076 f5076 t5076 check5076
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3943
  · exact area3947
  · exact area4034
  · exact area4236
  · exact area4522
  · exact area4732
  · exact area5056
  · exact area5076
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0447
