import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0187
def c3209 : Cut := ⟨3209,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3209 : AnnotatedLeaf := [⟨⟨10297303286301305,[0, 6, 2, 7, 10, 11, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨7578703641856848,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨4489301815446302,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8196541666096701,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13648955843909129,[0, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27846787784317647,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3209 : CornerProof.Search := (.branch (1,3) .done .done)
def c3254 : Cut := ⟨3254,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3254 : AnnotatedLeaf := [⟨⟨4671877960512684,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1898098988454585,[0, 2, 3, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨488485851915299,[0, 8, 5, 3, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12391418818435009,[0, 9, 8, 3, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨31101757209240269,[0, 9, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21505955209370087,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t3254 : CornerProof.Search := (.branch (1,0) .done .done)
def c3358 : Cut := ⟨3358,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-201660382674545)]⟩
def f3358 : AnnotatedLeaf := [⟨⟨13909694590610709,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨3415704625005732,[0, 6, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨14065262756798141,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12076671103562152,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨14553225182350349,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14037035779600851,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩]
def t3358 : CornerProof.Search := (.branch (2,3) .done .done)
def c3531 : Cut := ⟨3531,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3531 : AnnotatedLeaf := [⟨⟨239162397203614,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20206066549172957,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14981080117317473,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8558959730823696,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8079940085037159,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19992385158373034,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t3531 : CornerProof.Search := (.branch (0,0) .done .done)
def c4177 : Cut := ⟨4177,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4177 : AnnotatedLeaf := [⟨⟨15262505158115460,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11599668782178301,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13034684670574154,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨940189616723562,[6, 2, 7, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24267464718718565,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6953081091617890,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4177 : CornerProof.Search := (.branch (1,0) .done .done)
def c4317 : Cut := ⟨4317,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4317 : AnnotatedLeaf := [⟨⟨36647662224206831,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15862332747013503,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15653507533648579,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1583931625444109,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2245233997774106,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨64925909840806,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4317 : CornerProof.Search := (.branch (1,3) .done .done)
def c4320 : Cut := ⟨4320,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]⟩
def f4320 : AnnotatedLeaf := [⟨⟨10742193789420500,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12957402756853288,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9320782230663820,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2131760364814156,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3413259206436866,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33492195689739303,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t4320 : CornerProof.Search := (.branch (2,3) .done .done)
def c4415 : Cut := ⟨4415,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4415 : AnnotatedLeaf := [⟨⟨12192596712332024,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9359655429149837,[2, 7, 1, 11, 3, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨3757590670945153,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨703088787285372,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23371162067874179,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22673500370341367,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4415 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c3209,c3254,c3358,c3531,c4177,c4317,c4320,c4415]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3209,t3209,c3209.box),(f3254,t3254,c3254.box),(f3358,t3358,c3358.box),(f3531,t3531,c3531.box),(f4177,t4177,c4177.box),(f4317,t4317,c4317.box),(f4320,t4320,c4320.box),(f4415,t4415,c4415.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3209 : FifthStrict.CornerKernel.rawCheck f3209 t3209 c3209.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3209 : StrictCut c3209 := physical c3209 f3209 t3209 check3209
theorem check3254 : FifthStrict.CornerKernel.rawCheck f3254 t3254 c3254.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3254 : StrictCut c3254 := physical c3254 f3254 t3254 check3254
theorem check3358 : FifthStrict.CornerKernel.rawCheck f3358 t3358 c3358.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3358 : StrictCut c3358 := physical c3358 f3358 t3358 check3358
theorem check3531 : FifthStrict.CornerKernel.rawCheck f3531 t3531 c3531.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3531 : StrictCut c3531 := physical c3531 f3531 t3531 check3531
theorem check4177 : FifthStrict.CornerKernel.rawCheck f4177 t4177 c4177.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4177 : StrictCut c4177 := physical c4177 f4177 t4177 check4177
theorem check4317 : FifthStrict.CornerKernel.rawCheck f4317 t4317 c4317.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4317 : StrictCut c4317 := physical c4317 f4317 t4317 check4317
theorem check4320 : FifthStrict.CornerKernel.rawCheck f4320 t4320 c4320.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4320 : StrictCut c4320 := physical c4320 f4320 t4320 check4320
theorem check4415 : FifthStrict.CornerKernel.rawCheck f4415 t4415 c4415.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4415 : StrictCut c4415 := physical c4415 f4415 t4415 check4415
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3209
  · exact area3254
  · exact area3358
  · exact area3531
  · exact area4177
  · exact area4317
  · exact area4320
  · exact area4415
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0187
