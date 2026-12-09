import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0666
def c3960 : Cut := ⟨3960,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3960 : AnnotatedLeaf := [⟨⟨13459003018825896,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23341900631856881,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨35256690387245157,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t3960 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done)
def c3962 : Cut := ⟨3962,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3962 : AnnotatedLeaf := [⟨⟨13459003018825896,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23341900631856881,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨35256690387245157,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t3962 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done)
def c3964 : Cut := ⟨3964,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3964 : AnnotatedLeaf := [⟨⟨13459003018825896,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23341900631856881,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨35256690387245157,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t3964 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done)
def c4257 : Cut := ⟨4257,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f4257 : AnnotatedLeaf := [⟨⟨8747779017895118,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12895255099608208,[9, 6, 2, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨50414559920424608,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t4257 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done (.branch (0,1) .done .done)) .done))
def c4495 : Cut := ⟨4495,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8842363184923589),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f4495 : AnnotatedLeaf := [⟨⟨7759576633630550,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13183480503785932,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51114536900511453,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4495 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done))
def c4581 : Cut := ⟨4581,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4581 : AnnotatedLeaf := [⟨⟨895387159112134,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22211157013543028,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨48951049865272773,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4581 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))
def c4906 : Cut := ⟨4906,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-6458161865649292,-4305441243766195),(-8499052479285246,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4906 : AnnotatedLeaf := [⟨⟨25783978564388828,[6, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43591200051661539,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2682415421877568,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t4906 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done))
def c5180 : Cut := ⟨5180,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5180 : AnnotatedLeaf := [⟨⟨28849372215833839,[0, 7, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4819678606293204,[0, 9, 7, 2, 10, 1, 3, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38388543215800892,[0, 9, 7, 2, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t5180 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done)
def cuts : List Cut := [c3960,c3962,c3964,c4257,c4495,c4581,c4906,c5180]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3960,t3960,c3960.box),(f3962,t3962,c3962.box),(f3964,t3964,c3964.box),(f4257,t4257,c4257.box),(f4495,t4495,c4495.box),(f4581,t4581,c4581.box),(f4906,t4906,c4906.box),(f5180,t5180,c5180.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3960 : FifthStrict.CornerKernel.rawCheck f3960 t3960 c3960.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3960 : StrictCut c3960 := physical c3960 f3960 t3960 check3960
theorem check3962 : FifthStrict.CornerKernel.rawCheck f3962 t3962 c3962.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3962 : StrictCut c3962 := physical c3962 f3962 t3962 check3962
theorem check3964 : FifthStrict.CornerKernel.rawCheck f3964 t3964 c3964.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3964 : StrictCut c3964 := physical c3964 f3964 t3964 check3964
theorem check4257 : FifthStrict.CornerKernel.rawCheck f4257 t4257 c4257.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4257 : StrictCut c4257 := physical c4257 f4257 t4257 check4257
theorem check4495 : FifthStrict.CornerKernel.rawCheck f4495 t4495 c4495.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4495 : StrictCut c4495 := physical c4495 f4495 t4495 check4495
theorem check4581 : FifthStrict.CornerKernel.rawCheck f4581 t4581 c4581.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4581 : StrictCut c4581 := physical c4581 f4581 t4581 check4581
theorem check4906 : FifthStrict.CornerKernel.rawCheck f4906 t4906 c4906.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4906 : StrictCut c4906 := physical c4906 f4906 t4906 check4906
theorem check5180 : FifthStrict.CornerKernel.rawCheck f5180 t5180 c5180.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5180 : StrictCut c5180 := physical c5180 f5180 t5180 check5180
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3960
  · exact area3962
  · exact area3964
  · exact area4257
  · exact area4495
  · exact area4581
  · exact area4906
  · exact area5180
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0666
