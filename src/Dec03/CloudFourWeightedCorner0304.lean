import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0304
def c3378 : Cut := ⟨3378,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3378 : AnnotatedLeaf := [⟨⟨9366867827219149,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41836442927428837,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3236824965692726,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17617458317587222,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3378 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c3388 : Cut := ⟨3388,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3388 : AnnotatedLeaf := [⟨⟨34954656153976381,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15011659414672130,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16637159769080028,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5454118700199395,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t3388 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c3400 : Cut := ⟨3400,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3400 : AnnotatedLeaf := [⟨⟨7453689769038943,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3353393613194968,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16469572684437445,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44780937971256578,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3400 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c3403 : Cut := ⟨3403,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3403 : AnnotatedLeaf := [⟨⟨15069903784105769,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨768885945495691,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨48702586273830743,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨7516218034495731,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3403 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c3419 : Cut := ⟨3419,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3419 : AnnotatedLeaf := [⟨⟨34379561757771105,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1157863070290779,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21445237895366660,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15074931314499390,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3419 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c3458 : Cut := ⟨3458,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3458 : AnnotatedLeaf := [⟨⟨8787372008475352,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨67335011449611,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14314529444440253,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48888357573562718,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3458 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
def c3594 : Cut := ⟨3594,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3594 : AnnotatedLeaf := [⟨⟨10696562813592824,[0, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10729162966172275,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9185326563951472,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41446541694211363,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t3594 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c3600 : Cut := ⟨3600,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3600 : AnnotatedLeaf := [⟨⟨10965635320240901,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7314338820222431,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2444469212508179,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨51333150684956422,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t3600 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c3378,c3388,c3400,c3403,c3419,c3458,c3594,c3600]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3378,t3378,c3378.box),(f3388,t3388,c3388.box),(f3400,t3400,c3400.box),(f3403,t3403,c3403.box),(f3419,t3419,c3419.box),(f3458,t3458,c3458.box),(f3594,t3594,c3594.box),(f3600,t3600,c3600.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3378 : FifthStrict.CornerKernel.rawCheck f3378 t3378 c3378.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3378 : StrictCut c3378 := physical c3378 f3378 t3378 check3378
theorem check3388 : FifthStrict.CornerKernel.rawCheck f3388 t3388 c3388.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3388 : StrictCut c3388 := physical c3388 f3388 t3388 check3388
theorem check3400 : FifthStrict.CornerKernel.rawCheck f3400 t3400 c3400.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3400 : StrictCut c3400 := physical c3400 f3400 t3400 check3400
theorem check3403 : FifthStrict.CornerKernel.rawCheck f3403 t3403 c3403.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3403 : StrictCut c3403 := physical c3403 f3403 t3403 check3403
theorem check3419 : FifthStrict.CornerKernel.rawCheck f3419 t3419 c3419.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3419 : StrictCut c3419 := physical c3419 f3419 t3419 check3419
theorem check3458 : FifthStrict.CornerKernel.rawCheck f3458 t3458 c3458.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3458 : StrictCut c3458 := physical c3458 f3458 t3458 check3458
theorem check3594 : FifthStrict.CornerKernel.rawCheck f3594 t3594 c3594.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3594 : StrictCut c3594 := physical c3594 f3594 t3594 check3594
theorem check3600 : FifthStrict.CornerKernel.rawCheck f3600 t3600 c3600.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3600 : StrictCut c3600 := physical c3600 f3600 t3600 check3600
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3378
  · exact area3388
  · exact area3400
  · exact area3403
  · exact area3419
  · exact area3458
  · exact area3594
  · exact area3600
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0304
