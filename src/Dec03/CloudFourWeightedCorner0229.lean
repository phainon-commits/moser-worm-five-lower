import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0229
def c3144 : Cut := ⟨3144,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3144 : AnnotatedLeaf := [⟨⟨9713272379341039,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨62344321658586896,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t3144 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c3146 : Cut := ⟨3146,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3146 : AnnotatedLeaf := [⟨⟨9713272379341039,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨62344321658586896,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t3146 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c3211 : Cut := ⟨3211,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3211 : AnnotatedLeaf := [⟨⟨8524251100985101,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨63533342936942834,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3211 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c3591 : Cut := ⟨3591,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3591 : AnnotatedLeaf := [⟨⟨20327413194857490,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨51730180843070445,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t3591 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c3609 : Cut := ⟨3609,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3609 : AnnotatedLeaf := [⟨⟨45982978327472913,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨26074615710455022,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t3609 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c3669 : Cut := ⟨3669,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3669 : AnnotatedLeaf := [⟨⟨24609702766004862,[0, 9, 8, 2, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47447891271923073,[0, 9, 8, 5, 1, 7]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t3669 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c3688 : Cut := ⟨3688,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3688 : AnnotatedLeaf := [⟨⟨31676916961683338,[0, 2, 5, 10, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨40380677076244597,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t3688 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c3808 : Cut := ⟨3808,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3808 : AnnotatedLeaf := [⟨⟨6056804021219388,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨66000790016708547,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3808 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c3144,c3146,c3211,c3591,c3609,c3669,c3688,c3808]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3144,t3144,c3144.box),(f3146,t3146,c3146.box),(f3211,t3211,c3211.box),(f3591,t3591,c3591.box),(f3609,t3609,c3609.box),(f3669,t3669,c3669.box),(f3688,t3688,c3688.box),(f3808,t3808,c3808.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3144 : FifthStrict.CornerKernel.rawCheck f3144 t3144 c3144.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3144 : StrictCut c3144 := physical c3144 f3144 t3144 check3144
theorem check3146 : FifthStrict.CornerKernel.rawCheck f3146 t3146 c3146.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3146 : StrictCut c3146 := physical c3146 f3146 t3146 check3146
theorem check3211 : FifthStrict.CornerKernel.rawCheck f3211 t3211 c3211.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3211 : StrictCut c3211 := physical c3211 f3211 t3211 check3211
theorem check3591 : FifthStrict.CornerKernel.rawCheck f3591 t3591 c3591.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3591 : StrictCut c3591 := physical c3591 f3591 t3591 check3591
theorem check3609 : FifthStrict.CornerKernel.rawCheck f3609 t3609 c3609.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3609 : StrictCut c3609 := physical c3609 f3609 t3609 check3609
theorem check3669 : FifthStrict.CornerKernel.rawCheck f3669 t3669 c3669.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3669 : StrictCut c3669 := physical c3669 f3669 t3669 check3669
theorem check3688 : FifthStrict.CornerKernel.rawCheck f3688 t3688 c3688.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3688 : StrictCut c3688 := physical c3688 f3688 t3688 check3688
theorem check3808 : FifthStrict.CornerKernel.rawCheck f3808 t3808 c3808.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3808 : StrictCut c3808 := physical c3808 f3808 t3808 check3808
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3144
  · exact area3146
  · exact area3211
  · exact area3591
  · exact area3609
  · exact area3669
  · exact area3688
  · exact area3808
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0229
