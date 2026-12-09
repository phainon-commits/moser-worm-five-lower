import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0256
def c3232 : Cut := ⟨3232,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3232 : AnnotatedLeaf := [⟨⟨10828189988276343,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10209375295406900,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨51020028754244692,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3232 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c3252 : Cut := ⟨3252,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3252 : AnnotatedLeaf := [⟨⟨24523628600832271,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨12616428599766416,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨34917536837329247,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t3252 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done .done))
def c3255 : Cut := ⟨3255,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3255 : AnnotatedLeaf := [⟨⟨24523628600832271,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12616428599766416,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34917536837329247,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3255 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done .done))
def c3587 : Cut := ⟨3587,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3587 : AnnotatedLeaf := [⟨⟨45459730595157025,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15693432700949956,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10904430741820954,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t3587 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c3608 : Cut := ⟨3608,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3608 : AnnotatedLeaf := [⟨⟨4341076250374817,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨29469168939064000,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38247348848489118,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t3608 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c3682 : Cut := ⟨3682,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3682 : AnnotatedLeaf := [⟨⟨41321673377733414,[0, 9, 5, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨5603253059987963,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25132667600206558,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t3682 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c3745 : Cut := ⟨3745,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3745 : AnnotatedLeaf := [⟨⟨33477713914777530,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26585518031357174,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11994362091793230,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t3745 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c3951 : Cut := ⟨3951,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f3951 : AnnotatedLeaf := [⟨⟨53614266863270068,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14783183879240281,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3660143295417585,[0, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t3951 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c3232,c3252,c3255,c3587,c3608,c3682,c3745,c3951]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3232,t3232,c3232.box),(f3252,t3252,c3252.box),(f3255,t3255,c3255.box),(f3587,t3587,c3587.box),(f3608,t3608,c3608.box),(f3682,t3682,c3682.box),(f3745,t3745,c3745.box),(f3951,t3951,c3951.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3232 : FifthStrict.CornerKernel.rawCheck f3232 t3232 c3232.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3232 : StrictCut c3232 := physical c3232 f3232 t3232 check3232
theorem check3252 : FifthStrict.CornerKernel.rawCheck f3252 t3252 c3252.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3252 : StrictCut c3252 := physical c3252 f3252 t3252 check3252
theorem check3255 : FifthStrict.CornerKernel.rawCheck f3255 t3255 c3255.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3255 : StrictCut c3255 := physical c3255 f3255 t3255 check3255
theorem check3587 : FifthStrict.CornerKernel.rawCheck f3587 t3587 c3587.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3587 : StrictCut c3587 := physical c3587 f3587 t3587 check3587
theorem check3608 : FifthStrict.CornerKernel.rawCheck f3608 t3608 c3608.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3608 : StrictCut c3608 := physical c3608 f3608 t3608 check3608
theorem check3682 : FifthStrict.CornerKernel.rawCheck f3682 t3682 c3682.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3682 : StrictCut c3682 := physical c3682 f3682 t3682 check3682
theorem check3745 : FifthStrict.CornerKernel.rawCheck f3745 t3745 c3745.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3745 : StrictCut c3745 := physical c3745 f3745 t3745 check3745
theorem check3951 : FifthStrict.CornerKernel.rawCheck f3951 t3951 c3951.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3951 : StrictCut c3951 := physical c3951 f3951 t3951 check3951
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3232
  · exact area3252
  · exact area3255
  · exact area3587
  · exact area3608
  · exact area3682
  · exact area3745
  · exact area3951
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0256
