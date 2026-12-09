import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0090
def c5631 : Cut := ⟨5631,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5631 : AnnotatedLeaf := [⟨⟨11264872327536211,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14038511433030643,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨29741816945409212,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17012393331951869,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5631 : CornerProof.Search := (.branch (2,3) .done .done)
def c5728 : Cut := ⟨5728,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5728 : AnnotatedLeaf := [⟨⟨11921367977126959,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8500090342319462,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12915931678845353,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38720204039636159,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5728 : CornerProof.Search := (.branch (2,3) .done .done)
def c6097 : Cut := ⟨6097,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6097 : AnnotatedLeaf := [⟨⟨13501320426191738,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨24670198502906623,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5791178688778126,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28094896420051447,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6097 : CornerProof.Search := (.branch (2,0) .done .done)
def c6171 : Cut := ⟨6171,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6171 : AnnotatedLeaf := [⟨⟨10977378463318033,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17551978771633964,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17982142792202034,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25546094010773903,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6171 : CornerProof.Search := (.branch (2,3) .done .done)
def c6183 : Cut := ⟨6183,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6183 : AnnotatedLeaf := [⟨⟨20726967870054188,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24200650107280431,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨19177246596185901,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7952729464407413,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t6183 : CornerProof.Search := (.branch (2,0) .done .done)
def c6243 : Cut := ⟨6243,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6243 : AnnotatedLeaf := [⟨⟨26368850141514756,[4, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7416629827849296,[5, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨24041242208079500,[5, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14230871860484382,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t6243 : CornerProof.Search := (.branch (2,3) .done .done)
def c6257 : Cut := ⟨6257,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6257 : AnnotatedLeaf := [⟨⟨4333059770972487,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18266121067995688,[5, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨18024947326928519,[9, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31433465872031240,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t6257 : CornerProof.Search := (.branch (1,3) .done .done)
def c6262 : Cut := ⟨6262,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6262 : AnnotatedLeaf := [⟨⟨2356470749198806,[9, 2, 7, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24305728262207156,[9, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4529628708364069,[9, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40865766318157903,[5, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6262 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c5631,c5728,c6097,c6171,c6183,c6243,c6257,c6262]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5631,t5631,c5631.box),(f5728,t5728,c5728.box),(f6097,t6097,c6097.box),(f6171,t6171,c6171.box),(f6183,t6183,c6183.box),(f6243,t6243,c6243.box),(f6257,t6257,c6257.box),(f6262,t6262,c6262.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5631 : FifthStrict.CornerKernel.rawCheck f5631 t5631 c5631.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5631 : StrictCut c5631 := physical c5631 f5631 t5631 check5631
theorem check5728 : FifthStrict.CornerKernel.rawCheck f5728 t5728 c5728.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5728 : StrictCut c5728 := physical c5728 f5728 t5728 check5728
theorem check6097 : FifthStrict.CornerKernel.rawCheck f6097 t6097 c6097.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6097 : StrictCut c6097 := physical c6097 f6097 t6097 check6097
theorem check6171 : FifthStrict.CornerKernel.rawCheck f6171 t6171 c6171.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6171 : StrictCut c6171 := physical c6171 f6171 t6171 check6171
theorem check6183 : FifthStrict.CornerKernel.rawCheck f6183 t6183 c6183.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6183 : StrictCut c6183 := physical c6183 f6183 t6183 check6183
theorem check6243 : FifthStrict.CornerKernel.rawCheck f6243 t6243 c6243.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6243 : StrictCut c6243 := physical c6243 f6243 t6243 check6243
theorem check6257 : FifthStrict.CornerKernel.rawCheck f6257 t6257 c6257.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6257 : StrictCut c6257 := physical c6257 f6257 t6257 check6257
theorem check6262 : FifthStrict.CornerKernel.rawCheck f6262 t6262 c6262.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6262 : StrictCut c6262 := physical c6262 f6262 t6262 check6262
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5631
  · exact area5728
  · exact area6097
  · exact area6171
  · exact area6183
  · exact area6243
  · exact area6257
  · exact area6262
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0090
