import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0794
def c2867 : Cut := ⟨2867,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f2867 : AnnotatedLeaf := [⟨⟨34861654371712983,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37195939666214952,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2867 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (2,1) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done))
def c3140 : Cut := ⟨3140,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3140 : AnnotatedLeaf := [⟨⟨13302102579782297,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨58755491458145638,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3140 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) (.branch (0,0) .done .done) .done))) .done)
def c3653 : Cut := ⟨3653,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-16524122805139949,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3653 : AnnotatedLeaf := [⟨⟨23943974616249057,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48113619421678878,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t3653 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))) .done)
def c3656 : Cut := ⟨3656,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8903372188067682),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3656 : AnnotatedLeaf := [⟨⟨23943974616249057,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48113619421678878,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t3656 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (1,3) .done .done)))) .done)
def c3743 : Cut := ⟨3743,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3743 : AnnotatedLeaf := [⟨⟨64759991610041468,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7297602427886467,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t3743 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done) .done)
def c4007 : Cut := ⟨4007,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4007 : AnnotatedLeaf := [⟨⟨37279013209056616,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34778580828871319,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t4007 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)))
def c4578 : Cut := ⟨4578,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f4578 : AnnotatedLeaf := [⟨⟨44643025068529943,[6, 2, 7, 1, 8, 4, 0, 9]⟩,.terminal⟩,⟨⟨27414568969397992,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4578 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done) .done)
def c4582 : Cut := ⟨4582,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4582 : AnnotatedLeaf := [⟨⟨5293650113214225,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨66763943924713710,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4582 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (2,0) .done (.branch (2,1) (.branch (0,3) .done .done) .done)) .done) .done)
def cuts : List Cut := [c2867,c3140,c3653,c3656,c3743,c4007,c4578,c4582]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2867,t2867,c2867.box),(f3140,t3140,c3140.box),(f3653,t3653,c3653.box),(f3656,t3656,c3656.box),(f3743,t3743,c3743.box),(f4007,t4007,c4007.box),(f4578,t4578,c4578.box),(f4582,t4582,c4582.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2867 : FifthStrict.CornerKernel.rawCheck f2867 t2867 c2867.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2867 : StrictCut c2867 := physical c2867 f2867 t2867 check2867
theorem check3140 : FifthStrict.CornerKernel.rawCheck f3140 t3140 c3140.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3140 : StrictCut c3140 := physical c3140 f3140 t3140 check3140
theorem check3653 : FifthStrict.CornerKernel.rawCheck f3653 t3653 c3653.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3653 : StrictCut c3653 := physical c3653 f3653 t3653 check3653
theorem check3656 : FifthStrict.CornerKernel.rawCheck f3656 t3656 c3656.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3656 : StrictCut c3656 := physical c3656 f3656 t3656 check3656
theorem check3743 : FifthStrict.CornerKernel.rawCheck f3743 t3743 c3743.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3743 : StrictCut c3743 := physical c3743 f3743 t3743 check3743
theorem check4007 : FifthStrict.CornerKernel.rawCheck f4007 t4007 c4007.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4007 : StrictCut c4007 := physical c4007 f4007 t4007 check4007
theorem check4578 : FifthStrict.CornerKernel.rawCheck f4578 t4578 c4578.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4578 : StrictCut c4578 := physical c4578 f4578 t4578 check4578
theorem check4582 : FifthStrict.CornerKernel.rawCheck f4582 t4582 c4582.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4582 : StrictCut c4582 := physical c4582 f4582 t4582 check4582
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2867
  · exact area3140
  · exact area3653
  · exact area3656
  · exact area3743
  · exact area4007
  · exact area4578
  · exact area4582
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0794
