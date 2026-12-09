import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0004
def c2797 : Cut := ⟨2797,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2797 : AnnotatedLeaf := [⟨⟨46067074295516381,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25990519742411554,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩]
def t2797 : CornerProof.Search := (.branch (2,3) .done .done)
def c2877 : Cut := ⟨2877,[(56593902016227524,66026219018932111),(343100530973379353,346637649849393573),(0,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2877 : AnnotatedLeaf := [⟨⟨41144298854207848,[0, 6, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30913295183720087,[0, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t2877 : CornerProof.Search := (.branch (0,3) .done .done)
def c2947 : Cut := ⟨2947,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2947 : AnnotatedLeaf := [⟨⟨13856217407483431,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨58201376630444504,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2947 : CornerProof.Search := (.branch (1,0) .done .done)
def c3142 : Cut := ⟨3142,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3142 : AnnotatedLeaf := [⟨⟨9713272379341039,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨62344321658586896,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3142 : CornerProof.Search := (.branch (2,3) .done .done)
def c3210 : Cut := ⟨3210,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3210 : AnnotatedLeaf := [⟨⟨56589537170887099,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15468056867040836,[0, 9, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩]
def t3210 : CornerProof.Search := (.branch (2,0) .done .done)
def c3438 : Cut := ⟨3438,[(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3438 : AnnotatedLeaf := [⟨⟨14667008230619097,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨57390585807308838,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3438 : CornerProof.Search := (.branch (2,0) .done .done)
def c4221 : Cut := ⟨4221,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4221 : AnnotatedLeaf := [⟨⟨32452589795788680,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨39605004242139255,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t4221 : CornerProof.Search := (.branch (2,3) .done .done)
def c4241 : Cut := ⟨4241,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4241 : AnnotatedLeaf := [⟨⟨17164711285315020,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨54892882752612915,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t4241 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c2797,c2877,c2947,c3142,c3210,c3438,c4221,c4241]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2797,t2797,c2797.box),(f2877,t2877,c2877.box),(f2947,t2947,c2947.box),(f3142,t3142,c3142.box),(f3210,t3210,c3210.box),(f3438,t3438,c3438.box),(f4221,t4221,c4221.box),(f4241,t4241,c4241.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2797 : FifthStrict.CornerKernel.rawCheck f2797 t2797 c2797.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2797 : StrictCut c2797 := physical c2797 f2797 t2797 check2797
theorem check2877 : FifthStrict.CornerKernel.rawCheck f2877 t2877 c2877.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2877 : StrictCut c2877 := physical c2877 f2877 t2877 check2877
theorem check2947 : FifthStrict.CornerKernel.rawCheck f2947 t2947 c2947.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2947 : StrictCut c2947 := physical c2947 f2947 t2947 check2947
theorem check3142 : FifthStrict.CornerKernel.rawCheck f3142 t3142 c3142.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3142 : StrictCut c3142 := physical c3142 f3142 t3142 check3142
theorem check3210 : FifthStrict.CornerKernel.rawCheck f3210 t3210 c3210.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3210 : StrictCut c3210 := physical c3210 f3210 t3210 check3210
theorem check3438 : FifthStrict.CornerKernel.rawCheck f3438 t3438 c3438.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3438 : StrictCut c3438 := physical c3438 f3438 t3438 check3438
theorem check4221 : FifthStrict.CornerKernel.rawCheck f4221 t4221 c4221.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4221 : StrictCut c4221 := physical c4221 f4221 t4221 check4221
theorem check4241 : FifthStrict.CornerKernel.rawCheck f4241 t4241 c4241.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4241 : StrictCut c4241 := physical c4241 f4241 t4241 check4241
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2797
  · exact area2877
  · exact area2947
  · exact area3142
  · exact area3210
  · exact area3438
  · exact area4221
  · exact area4241
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0004
