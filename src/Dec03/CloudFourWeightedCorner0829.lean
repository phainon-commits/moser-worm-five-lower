import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0829
def c2868 : Cut := ⟨2868,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-11839963420357035,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2868 : AnnotatedLeaf := [⟨⟨1104992324979917,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20754377662831871,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31392699504336298,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18805524545779848,[0, 2, 7, 1, 3, 12]⟩,(.rotate 1 .terminal)⟩]
def t2868 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (1,1) .done .done))) .done))
def c3239 : Cut := ⟨3239,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3239 : AnnotatedLeaf := [⟨⟨15667744945641224,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨28114278155351114,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15023570015539871,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13252000921395725,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t3239 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done) .done))
def c3404 : Cut := ⟨3404,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3404 : AnnotatedLeaf := [⟨⟨7453689769038943,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3353393613194968,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16469572684437445,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44780937971256578,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3404 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,1) (.branch (0,3) .done .done) .done) .done) .done))
def c3461 : Cut := ⟨3461,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f3461 : AnnotatedLeaf := [⟨⟨4121573101917139,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5706663556003476,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24851442998783741,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37377914381223579,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3461 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done)) .done))
def c3604 : Cut := ⟨3604,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3604 : AnnotatedLeaf := [⟨⟨16434231821268762,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30198553602614871,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14937469852599402,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10487338761444900,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t3604 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done))) .done)
def c4223 : Cut := ⟨4223,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4223 : AnnotatedLeaf := [⟨⟨12037841139632558,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨21336569495122724,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16537178416200522,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22146004986972131,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4223 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))) .done)
def c4231 : Cut := ⟨4231,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4231 : AnnotatedLeaf := [⟨⟨12037841139632558,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨21336569495122724,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨16537178416200522,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22146004986972131,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 8 .terminal)⟩]
def t4231 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (1,1) .done .done)))) .done)
def c4655 : Cut := ⟨4655,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4655 : AnnotatedLeaf := [⟨⟨14861325295942831,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30364336148929961,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21877355901712256,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4954576691342886,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t4655 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)))
def cuts : List Cut := [c2868,c3239,c3404,c3461,c3604,c4223,c4231,c4655]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2868,t2868,c2868.box),(f3239,t3239,c3239.box),(f3404,t3404,c3404.box),(f3461,t3461,c3461.box),(f3604,t3604,c3604.box),(f4223,t4223,c4223.box),(f4231,t4231,c4231.box),(f4655,t4655,c4655.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2868 : FifthStrict.CornerKernel.rawCheck f2868 t2868 c2868.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2868 : StrictCut c2868 := physical c2868 f2868 t2868 check2868
theorem check3239 : FifthStrict.CornerKernel.rawCheck f3239 t3239 c3239.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3239 : StrictCut c3239 := physical c3239 f3239 t3239 check3239
theorem check3404 : FifthStrict.CornerKernel.rawCheck f3404 t3404 c3404.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3404 : StrictCut c3404 := physical c3404 f3404 t3404 check3404
theorem check3461 : FifthStrict.CornerKernel.rawCheck f3461 t3461 c3461.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3461 : StrictCut c3461 := physical c3461 f3461 t3461 check3461
theorem check3604 : FifthStrict.CornerKernel.rawCheck f3604 t3604 c3604.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3604 : StrictCut c3604 := physical c3604 f3604 t3604 check3604
theorem check4223 : FifthStrict.CornerKernel.rawCheck f4223 t4223 c4223.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4223 : StrictCut c4223 := physical c4223 f4223 t4223 check4223
theorem check4231 : FifthStrict.CornerKernel.rawCheck f4231 t4231 c4231.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4231 : StrictCut c4231 := physical c4231 f4231 t4231 check4231
theorem check4655 : FifthStrict.CornerKernel.rawCheck f4655 t4655 c4655.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4655 : StrictCut c4655 := physical c4655 f4655 t4655 check4655
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2868
  · exact area3239
  · exact area3404
  · exact area3461
  · exact area3604
  · exact area4223
  · exact area4231
  · exact area4655
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0829
