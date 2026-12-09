import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0086
def c3212 : Cut := ⟨3212,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3212 : AnnotatedLeaf := [⟨⟨21387579786518113,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24490305854699807,[0, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7621104491916586,[0, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18558603904793427,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3212 : CornerProof.Search := (.branch (2,3) .done .done)
def c3295 : Cut := ⟨3295,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3295 : AnnotatedLeaf := [⟨⟨7453689769038943,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3353393613194968,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16469572684437445,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44780937971256578,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3295 : CornerProof.Search := (.branch (2,1) .done .done)
def c3457 : Cut := ⟨3457,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f3457 : AnnotatedLeaf := [⟨⟨743227892840220,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3148565647595544,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22085754295861939,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨46080046201630231,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t3457 : CornerProof.Search := (.branch (0,3) .done .done)
def c3571 : Cut := ⟨3571,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3571 : AnnotatedLeaf := [⟨⟨4360142901588958,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15290561719102850,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20951709164790210,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31455180252445916,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3571 : CornerProof.Search := (.branch (0,3) .done .done)
def c3602 : Cut := ⟨3602,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3602 : AnnotatedLeaf := [⟨⟨16434231821268762,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30198553602614871,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14937469852599402,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 7 true) (.cut 1 6 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal .terminal) .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10487338761444900,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t3602 : CornerProof.Search := (.branch (1,3) .done .done)
def c3643 : Cut := ⟨3643,[(66026219018932111,75458536021636699),(84890853024341283,86659412462348393),(0,7074237752028440),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3643 : AnnotatedLeaf := [⟨⟨11004524925888199,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨3001682439249198,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14225160129010212,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨43826226543780326,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t3643 : CornerProof.Search := (.branch (2,1) .done .done)
def c3661 : Cut := ⟨3661,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3661 : AnnotatedLeaf := [⟨⟨30325994807545538,[0, 9, 8, 2, 5, 1, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20286809605308246,[0, 8, 5, 10, 11, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3632626734039916,[0, 9, 8, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17812162891034234,[0, 9, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t3661 : CornerProof.Search := (.branch (2,3) .done .done)
def c3670 : Cut := ⟨3670,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3670 : AnnotatedLeaf := [⟨⟨34144947419730382,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3377829063909170,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5562992392528745,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28971825161759637,[0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3670 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c3212,c3295,c3457,c3571,c3602,c3643,c3661,c3670]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3212,t3212,c3212.box),(f3295,t3295,c3295.box),(f3457,t3457,c3457.box),(f3571,t3571,c3571.box),(f3602,t3602,c3602.box),(f3643,t3643,c3643.box),(f3661,t3661,c3661.box),(f3670,t3670,c3670.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3212 : FifthStrict.CornerKernel.rawCheck f3212 t3212 c3212.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3212 : StrictCut c3212 := physical c3212 f3212 t3212 check3212
theorem check3295 : FifthStrict.CornerKernel.rawCheck f3295 t3295 c3295.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3295 : StrictCut c3295 := physical c3295 f3295 t3295 check3295
theorem check3457 : FifthStrict.CornerKernel.rawCheck f3457 t3457 c3457.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3457 : StrictCut c3457 := physical c3457 f3457 t3457 check3457
theorem check3571 : FifthStrict.CornerKernel.rawCheck f3571 t3571 c3571.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3571 : StrictCut c3571 := physical c3571 f3571 t3571 check3571
theorem check3602 : FifthStrict.CornerKernel.rawCheck f3602 t3602 c3602.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3602 : StrictCut c3602 := physical c3602 f3602 t3602 check3602
theorem check3643 : FifthStrict.CornerKernel.rawCheck f3643 t3643 c3643.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3643 : StrictCut c3643 := physical c3643 f3643 t3643 check3643
theorem check3661 : FifthStrict.CornerKernel.rawCheck f3661 t3661 c3661.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3661 : StrictCut c3661 := physical c3661 f3661 t3661 check3661
theorem check3670 : FifthStrict.CornerKernel.rawCheck f3670 t3670 c3670.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3670 : StrictCut c3670 := physical c3670 f3670 t3670 check3670
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3212
  · exact area3295
  · exact area3457
  · exact area3571
  · exact area3602
  · exact area3643
  · exact area3661
  · exact area3670
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0086
