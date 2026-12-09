import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0035
def c3610 : Cut := ⟨3610,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3610 : AnnotatedLeaf := [⟨⟨4341076250374817,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29469168939064000,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38247348848489118,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t3610 : CornerProof.Search := (.branch (2,0) .done .done)
def c3645 : Cut := ⟨3645,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3645 : AnnotatedLeaf := [⟨⟨14614507499948627,[0, 8, 2, 10, 11, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18539445159633029,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38903641378346279,[0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3645 : CornerProof.Search := (.branch (1,1) .done .done)
def c3659 : Cut := ⟨3659,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3659 : AnnotatedLeaf := [⟨⟨9378531276196042,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨52732430927350301,[0, 9, 8, 2, 5, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9946631834381591,[0, 9, 8, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t3659 : CornerProof.Search := (.branch (0,3) .done .done)
def c3676 : Cut := ⟨3676,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3676 : AnnotatedLeaf := [⟨⟨11984475273503593,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨26409701871008165,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33663416893416177,[0, 9, 8, 5, 10, 11, 7]⟩,(.rotate 4 .terminal)⟩]
def t3676 : CornerProof.Search := (.branch (2,3) .done .done)
def c3679 : Cut := ⟨3679,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3679 : AnnotatedLeaf := [⟨⟨11984475273503593,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨26409701871008165,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33663416893416177,[0, 9, 8, 5, 10, 11, 7]⟩,(.rotate 4 .terminal)⟩]
def t3679 : CornerProof.Search := (.branch (2,3) .done .done)
def c3764 : Cut := ⟨3764,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3764 : AnnotatedLeaf := [⟨⟨4295016743694321,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨42071284925630276,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25691292368603337,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3764 : CornerProof.Search := (.branch (1,3) .done .done)
def c3769 : Cut := ⟨3769,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3769 : AnnotatedLeaf := [⟨⟨32112257127516191,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4456846286914931,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨35488490623496813,[6, 2, 10, 1, 11, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t3769 : CornerProof.Search := (.branch (2,3) .done .done)
def c3861 : Cut := ⟨3861,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3861 : AnnotatedLeaf := [⟨⟨819516853658471,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7849606832773418,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨63388470351496046,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3861 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c3610,c3645,c3659,c3676,c3679,c3764,c3769,c3861]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3610,t3610,c3610.box),(f3645,t3645,c3645.box),(f3659,t3659,c3659.box),(f3676,t3676,c3676.box),(f3679,t3679,c3679.box),(f3764,t3764,c3764.box),(f3769,t3769,c3769.box),(f3861,t3861,c3861.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3610 : FifthStrict.CornerKernel.rawCheck f3610 t3610 c3610.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3610 : StrictCut c3610 := physical c3610 f3610 t3610 check3610
theorem check3645 : FifthStrict.CornerKernel.rawCheck f3645 t3645 c3645.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3645 : StrictCut c3645 := physical c3645 f3645 t3645 check3645
theorem check3659 : FifthStrict.CornerKernel.rawCheck f3659 t3659 c3659.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3659 : StrictCut c3659 := physical c3659 f3659 t3659 check3659
theorem check3676 : FifthStrict.CornerKernel.rawCheck f3676 t3676 c3676.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3676 : StrictCut c3676 := physical c3676 f3676 t3676 check3676
theorem check3679 : FifthStrict.CornerKernel.rawCheck f3679 t3679 c3679.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3679 : StrictCut c3679 := physical c3679 f3679 t3679 check3679
theorem check3764 : FifthStrict.CornerKernel.rawCheck f3764 t3764 c3764.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3764 : StrictCut c3764 := physical c3764 f3764 t3764 check3764
theorem check3769 : FifthStrict.CornerKernel.rawCheck f3769 t3769 c3769.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3769 : StrictCut c3769 := physical c3769 f3769 t3769 check3769
theorem check3861 : FifthStrict.CornerKernel.rawCheck f3861 t3861 c3861.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3861 : StrictCut c3861 := physical c3861 f3861 t3861 check3861
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3610
  · exact area3645
  · exact area3659
  · exact area3676
  · exact area3679
  · exact area3764
  · exact area3769
  · exact area3861
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0035
