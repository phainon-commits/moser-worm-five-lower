import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0512
def c3067 : Cut := ⟨3067,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3537118876014220,3597886077638097),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3067 : AnnotatedLeaf := [⟨⟨7864618663396934,[6, 2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨4472582724247246,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨26148020493271083,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33572372157012672,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t3067 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done (.branch (1,1) .done .done)))
def c3129 : Cut := ⟨3129,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3129 : AnnotatedLeaf := [⟨⟨3214063629038046,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29902161941206991,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25758320728623709,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13183047739059188,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t3129 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c3136 : Cut := ⟨3136,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3136 : AnnotatedLeaf := [⟨⟨19314667777890822,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12824181812304839,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6796879827409241,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33121864620323033,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t3136 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)
def c3186 : Cut := ⟨3186,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3186 : AnnotatedLeaf := [⟨⟨9326311786315102,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5156587562154832,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40346478325941414,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17228216363516586,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3186 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c3204 : Cut := ⟨3204,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3204 : AnnotatedLeaf := [⟨⟨4654395126220024,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨44727332913230144,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7846312784073255,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14829553214404510,[0, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t3204 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c3396 : Cut := ⟨3396,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3396 : AnnotatedLeaf := [⟨⟨7453689769038943,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3353393613194968,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16469572684437445,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44780937971256578,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3396 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c3408 : Cut := ⟨3408,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3408 : AnnotatedLeaf := [⟨⟨7453689769038943,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3353393613194968,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16469572684437445,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44780937971256578,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3408 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c3456 : Cut := ⟨3456,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3456 : AnnotatedLeaf := [⟨⟨8059896544679569,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11688170855924407,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10941201299712945,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41368325337611013,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3456 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def cuts : List Cut := [c3067,c3129,c3136,c3186,c3204,c3396,c3408,c3456]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3067,t3067,c3067.box),(f3129,t3129,c3129.box),(f3136,t3136,c3136.box),(f3186,t3186,c3186.box),(f3204,t3204,c3204.box),(f3396,t3396,c3396.box),(f3408,t3408,c3408.box),(f3456,t3456,c3456.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3067 : FifthStrict.CornerKernel.rawCheck f3067 t3067 c3067.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3067 : StrictCut c3067 := physical c3067 f3067 t3067 check3067
theorem check3129 : FifthStrict.CornerKernel.rawCheck f3129 t3129 c3129.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3129 : StrictCut c3129 := physical c3129 f3129 t3129 check3129
theorem check3136 : FifthStrict.CornerKernel.rawCheck f3136 t3136 c3136.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3136 : StrictCut c3136 := physical c3136 f3136 t3136 check3136
theorem check3186 : FifthStrict.CornerKernel.rawCheck f3186 t3186 c3186.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3186 : StrictCut c3186 := physical c3186 f3186 t3186 check3186
theorem check3204 : FifthStrict.CornerKernel.rawCheck f3204 t3204 c3204.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3204 : StrictCut c3204 := physical c3204 f3204 t3204 check3204
theorem check3396 : FifthStrict.CornerKernel.rawCheck f3396 t3396 c3396.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3396 : StrictCut c3396 := physical c3396 f3396 t3396 check3396
theorem check3408 : FifthStrict.CornerKernel.rawCheck f3408 t3408 c3408.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3408 : StrictCut c3408 := physical c3408 f3408 t3408 check3408
theorem check3456 : FifthStrict.CornerKernel.rawCheck f3456 t3456 c3456.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3456 : StrictCut c3456 := physical c3456 f3456 t3456 check3456
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3067
  · exact area3129
  · exact area3136
  · exact area3186
  · exact area3204
  · exact area3396
  · exact area3408
  · exact area3456
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0512
