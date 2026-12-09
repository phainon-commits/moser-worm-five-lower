import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0761
def c2902 : Cut := ⟨2902,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(1359848396685639,5439393586742556),(-4305441243766195,0)]⟩
def f2902 : AnnotatedLeaf := [⟨⟨15796660176383276,[0, 9, 2, 7, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4162294653869396,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16296495819935489,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10514910663054790,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8842840062080932,[0, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16444392662604050,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t2902 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,3) .done .done))) .done)
def c2907 : Cut := ⟨2907,[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(0,10611356628042660),(16318180760227669,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f2907 : AnnotatedLeaf := [⟨⟨11392406498028059,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11946844504038453,[0, 9, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8285345084701073,[0, 9, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10549698628304421,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27493254204762747,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨2390045118093180,[2, 7, 10, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t2907 : CornerProof.Search := (.branch (0,0) (.branch (1,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done)
def c3279 : Cut := ⟨3279,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f3279 : AnnotatedLeaf := [⟨⟨1744151901960224,[0, 9, 6, 2, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9399633414667644,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1431500918958682,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨715830299293535,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49145939644353920,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9620537858693928,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3279 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done)))
def c3541 : Cut := ⟨3541,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,1768559438007110),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3541 : AnnotatedLeaf := [⟨⟨10846714493340734,[12, 0, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨12855718407652008,[12, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨26787608912886111,[12, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1236797626167703,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨8797834482909746,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨11532920114971632,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.rotate 2 .terminal)⟩]
def t3541 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) (.branch (1,1) .done .done) .done)))
def c3640 : Cut := ⟨3640,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3640 : AnnotatedLeaf := [⟨⟨9646071385437602,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1172381665510724,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7250060981818003,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨284883444738954,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5857372518186251,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨47846824042236399,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3640 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)
def c3641 : Cut := ⟨3641,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3641 : AnnotatedLeaf := [⟨⟨9646071385437602,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1172381665510724,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7250060981818003,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨284883444738954,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5857372518186251,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨47846824042236399,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3641 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)
def c3658 : Cut := ⟨3658,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3658 : AnnotatedLeaf := [⟨⟨276764500007567,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18528550142000638,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19678436293666118,[0, 9, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7317287777261382,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6926888811630339,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19329666513361889,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3658 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done .done))))
def c4037 : Cut := ⟨4037,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4037 : AnnotatedLeaf := [⟨⟨11793069635193843,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨128237297229598,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨112490983550054,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6645167174848402,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33701960245900105,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19676668701205931,[2, 7, 10, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩]
def t4037 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,1) .done .done)) .done))
def cuts : List Cut := [c2902,c2907,c3279,c3541,c3640,c3641,c3658,c4037]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2902,t2902,c2902.box),(f2907,t2907,c2907.box),(f3279,t3279,c3279.box),(f3541,t3541,c3541.box),(f3640,t3640,c3640.box),(f3641,t3641,c3641.box),(f3658,t3658,c3658.box),(f4037,t4037,c4037.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2902 : FifthStrict.CornerKernel.rawCheck f2902 t2902 c2902.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2902 : StrictCut c2902 := physical c2902 f2902 t2902 check2902
theorem check2907 : FifthStrict.CornerKernel.rawCheck f2907 t2907 c2907.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2907 : StrictCut c2907 := physical c2907 f2907 t2907 check2907
theorem check3279 : FifthStrict.CornerKernel.rawCheck f3279 t3279 c3279.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3279 : StrictCut c3279 := physical c3279 f3279 t3279 check3279
theorem check3541 : FifthStrict.CornerKernel.rawCheck f3541 t3541 c3541.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3541 : StrictCut c3541 := physical c3541 f3541 t3541 check3541
theorem check3640 : FifthStrict.CornerKernel.rawCheck f3640 t3640 c3640.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3640 : StrictCut c3640 := physical c3640 f3640 t3640 check3640
theorem check3641 : FifthStrict.CornerKernel.rawCheck f3641 t3641 c3641.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3641 : StrictCut c3641 := physical c3641 f3641 t3641 check3641
theorem check3658 : FifthStrict.CornerKernel.rawCheck f3658 t3658 c3658.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3658 : StrictCut c3658 := physical c3658 f3658 t3658 check3658
theorem check4037 : FifthStrict.CornerKernel.rawCheck f4037 t4037 c4037.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4037 : StrictCut c4037 := physical c4037 f4037 t4037 check4037
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2902
  · exact area2907
  · exact area3279
  · exact area3541
  · exact area3640
  · exact area3641
  · exact area3658
  · exact area4037
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0761
