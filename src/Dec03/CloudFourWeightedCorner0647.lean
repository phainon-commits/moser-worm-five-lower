import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0647
def c3367 : Cut := ⟨3367,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3367 : AnnotatedLeaf := [⟨⟨15779850364673326,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨56277743673254609,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3367 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)
def c3597 : Cut := ⟨3597,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3597 : AnnotatedLeaf := [⟨⟨29283877706442694,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨42773716331485241,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t3597 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c3601 : Cut := ⟨3601,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3601 : AnnotatedLeaf := [⟨⟨31448620201142297,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨40608973836785638,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t3601 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c3603 : Cut := ⟨3603,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3603 : AnnotatedLeaf := [⟨⟨50916301919684689,[0, 6, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21141292118243246,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t3603 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)
def c3801 : Cut := ⟨3801,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3801 : AnnotatedLeaf := [⟨⟨40473662285261366,[0, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨31583931752666569,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3801 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done))
def c5138 : Cut := ⟨5138,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f5138 : AnnotatedLeaf := [⟨⟨10643954717107237,[0, 6, 2, 7, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨61413639320820698,[0, 9, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t5138 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,1) .done (.branch (0,1) .done .done)) .done) .done)
def c5494 : Cut := ⟨5494,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f5494 : AnnotatedLeaf := [⟨⟨47407888930938481,[0, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24649705106989454,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t5494 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))
def c5693 : Cut := ⟨5693,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5693 : AnnotatedLeaf := [⟨⟨29493518107368969,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨42564075930558966,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t5693 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done)))
def cuts : List Cut := [c3367,c3597,c3601,c3603,c3801,c5138,c5494,c5693]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3367,t3367,c3367.box),(f3597,t3597,c3597.box),(f3601,t3601,c3601.box),(f3603,t3603,c3603.box),(f3801,t3801,c3801.box),(f5138,t5138,c5138.box),(f5494,t5494,c5494.box),(f5693,t5693,c5693.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3367 : FifthStrict.CornerKernel.rawCheck f3367 t3367 c3367.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3367 : StrictCut c3367 := physical c3367 f3367 t3367 check3367
theorem check3597 : FifthStrict.CornerKernel.rawCheck f3597 t3597 c3597.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3597 : StrictCut c3597 := physical c3597 f3597 t3597 check3597
theorem check3601 : FifthStrict.CornerKernel.rawCheck f3601 t3601 c3601.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3601 : StrictCut c3601 := physical c3601 f3601 t3601 check3601
theorem check3603 : FifthStrict.CornerKernel.rawCheck f3603 t3603 c3603.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3603 : StrictCut c3603 := physical c3603 f3603 t3603 check3603
theorem check3801 : FifthStrict.CornerKernel.rawCheck f3801 t3801 c3801.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3801 : StrictCut c3801 := physical c3801 f3801 t3801 check3801
theorem check5138 : FifthStrict.CornerKernel.rawCheck f5138 t5138 c5138.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5138 : StrictCut c5138 := physical c5138 f5138 t5138 check5138
theorem check5494 : FifthStrict.CornerKernel.rawCheck f5494 t5494 c5494.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5494 : StrictCut c5494 := physical c5494 f5494 t5494 check5494
theorem check5693 : FifthStrict.CornerKernel.rawCheck f5693 t5693 c5693.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5693 : StrictCut c5693 := physical c5693 f5693 t5693 check5693
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3367
  · exact area3597
  · exact area3601
  · exact area3603
  · exact area3801
  · exact area5138
  · exact area5494
  · exact area5693
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0647
