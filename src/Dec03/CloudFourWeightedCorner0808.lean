import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0808
def c3424 : Cut := ⟨3424,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3424 : AnnotatedLeaf := [⟨⟨28837393692851551,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33849593972443239,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9370606372633145,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3424 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))))
def c3681 : Cut := ⟨3681,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10079419136329121),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3681 : AnnotatedLeaf := [⟨⟨21508540347613791,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨31272492129878399,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19276561560435744,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t3681 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done .done) .done))) .done)
def c3955 : Cut := ⟨3955,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3955 : AnnotatedLeaf := [⟨⟨9854115648244415,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨30884138591502114,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31319339798181405,[0, 9, 6, 2, 7, 10, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t3955 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done))
def c4113 : Cut := ⟨4113,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4113 : AnnotatedLeaf := [⟨⟨28848602424556732,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9458259761407278,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨33750731851963925,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t4113 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (0,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done) .done)
def c5130 : Cut := ⟨5130,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(449887264920160,2152720621883097)]⟩
def f5130 : AnnotatedLeaf := [⟨⟨18234619505463438,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨20905484383235552,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨32917490149228945,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5130 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (0,3) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)) .done)
def c5340 : Cut := ⟨5340,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5340 : AnnotatedLeaf := [⟨⟨16248720770397215,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨177787341481809,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨55631085926048911,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5340 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done))
def c5601 : Cut := ⟨5601,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5601 : AnnotatedLeaf := [⟨⟨11423194990001404,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨37019232144799033,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23615166903127498,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5601 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done))
def c6215 : Cut := ⟨6215,[(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1352256588721788,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17187742261463829),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6215 : AnnotatedLeaf := [⟨⟨28572219181555984,[0, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨14603304417573174,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28882070438798776,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6215 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) (.branch (0,3) .done .done) .done))))
def cuts : List Cut := [c3424,c3681,c3955,c4113,c5130,c5340,c5601,c6215]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3424,t3424,c3424.box),(f3681,t3681,c3681.box),(f3955,t3955,c3955.box),(f4113,t4113,c4113.box),(f5130,t5130,c5130.box),(f5340,t5340,c5340.box),(f5601,t5601,c5601.box),(f6215,t6215,c6215.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3424 : FifthStrict.CornerKernel.rawCheck f3424 t3424 c3424.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3424 : StrictCut c3424 := physical c3424 f3424 t3424 check3424
theorem check3681 : FifthStrict.CornerKernel.rawCheck f3681 t3681 c3681.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3681 : StrictCut c3681 := physical c3681 f3681 t3681 check3681
theorem check3955 : FifthStrict.CornerKernel.rawCheck f3955 t3955 c3955.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3955 : StrictCut c3955 := physical c3955 f3955 t3955 check3955
theorem check4113 : FifthStrict.CornerKernel.rawCheck f4113 t4113 c4113.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4113 : StrictCut c4113 := physical c4113 f4113 t4113 check4113
theorem check5130 : FifthStrict.CornerKernel.rawCheck f5130 t5130 c5130.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5130 : StrictCut c5130 := physical c5130 f5130 t5130 check5130
theorem check5340 : FifthStrict.CornerKernel.rawCheck f5340 t5340 c5340.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5340 : StrictCut c5340 := physical c5340 f5340 t5340 check5340
theorem check5601 : FifthStrict.CornerKernel.rawCheck f5601 t5601 c5601.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5601 : StrictCut c5601 := physical c5601 f5601 t5601 check5601
theorem check6215 : FifthStrict.CornerKernel.rawCheck f6215 t6215 c6215.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6215 : StrictCut c6215 := physical c6215 f6215 t6215 check6215
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3424
  · exact area3681
  · exact area3955
  · exact area4113
  · exact area5130
  · exact area5340
  · exact area5601
  · exact area6215
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0808
