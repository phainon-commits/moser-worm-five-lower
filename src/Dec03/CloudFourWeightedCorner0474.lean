import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0474
def c3585 : Cut := ⟨3585,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3585 : AnnotatedLeaf := [⟨⟨1045187619299988,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨32168672426928108,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38843733991699838,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t3585 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def c3675 : Cut := ⟨3675,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3675 : AnnotatedLeaf := [⟨⟨12541309710903381,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23417366261862427,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36098918065162126,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩]
def t3675 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c3694 : Cut := ⟨3694,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3694 : AnnotatedLeaf := [⟨⟨7334636860687825,[0, 9, 6, 2, 10, 1, 8, 5, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2457457303158671,[0, 6, 2, 10, 1, 3, 5, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨62265499874081439,[0, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t3694 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c3795 : Cut := ⟨3795,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3795 : AnnotatedLeaf := [⟨⟨40412099303334310,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19818757701795035,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11826737032798590,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3795 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)
def c3855 : Cut := ⟨3855,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3855 : AnnotatedLeaf := [⟨⟨2109536287493848,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨17225927580931232,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨52722130169502855,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3855 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))
def c3905 : Cut := ⟨3905,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3905 : AnnotatedLeaf := [⟨⟨24042613319978854,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39551517403294376,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8463463314654705,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3905 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c3934 : Cut := ⟨3934,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3934 : AnnotatedLeaf := [⟨⟨24042613319978854,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39551517403294376,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8463463314654705,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3934 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c3995 : Cut := ⟨3995,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f3995 : AnnotatedLeaf := [⟨⟨14256626772059639,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8626290499434214,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨49174676766434081,[0, 9, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 4 8 true (.side 6 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩]
def t3995 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (1,3) .done .done)))
def cuts : List Cut := [c3585,c3675,c3694,c3795,c3855,c3905,c3934,c3995]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3585,t3585,c3585.box),(f3675,t3675,c3675.box),(f3694,t3694,c3694.box),(f3795,t3795,c3795.box),(f3855,t3855,c3855.box),(f3905,t3905,c3905.box),(f3934,t3934,c3934.box),(f3995,t3995,c3995.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3585 : FifthStrict.CornerKernel.rawCheck f3585 t3585 c3585.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3585 : StrictCut c3585 := physical c3585 f3585 t3585 check3585
theorem check3675 : FifthStrict.CornerKernel.rawCheck f3675 t3675 c3675.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3675 : StrictCut c3675 := physical c3675 f3675 t3675 check3675
theorem check3694 : FifthStrict.CornerKernel.rawCheck f3694 t3694 c3694.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3694 : StrictCut c3694 := physical c3694 f3694 t3694 check3694
theorem check3795 : FifthStrict.CornerKernel.rawCheck f3795 t3795 c3795.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3795 : StrictCut c3795 := physical c3795 f3795 t3795 check3795
theorem check3855 : FifthStrict.CornerKernel.rawCheck f3855 t3855 c3855.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3855 : StrictCut c3855 := physical c3855 f3855 t3855 check3855
theorem check3905 : FifthStrict.CornerKernel.rawCheck f3905 t3905 c3905.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3905 : StrictCut c3905 := physical c3905 f3905 t3905 check3905
theorem check3934 : FifthStrict.CornerKernel.rawCheck f3934 t3934 c3934.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3934 : StrictCut c3934 := physical c3934 f3934 t3934 check3934
theorem check3995 : FifthStrict.CornerKernel.rawCheck f3995 t3995 c3995.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3995 : StrictCut c3995 := physical c3995 f3995 t3995 check3995
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3585
  · exact area3675
  · exact area3694
  · exact area3795
  · exact area3855
  · exact area3905
  · exact area3934
  · exact area3995
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0474
