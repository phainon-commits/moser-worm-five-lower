import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0121
def c2117 : Cut := ⟨2117,[(0,9432317002704587),(436834181187756186,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(6994523287446548,8610882487532388),(-13598483966856393,-11332479799946417),(12916323731298582,13454503886769356),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f2117 : AnnotatedLeaf := [⟨⟨35777385932611072,[0, 6, 10, 1, 11, 7, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28367933261271808,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7124582147496960,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨643786085788672,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨143906610759424,[10, 1, 11, 8, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t2117 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)
def c2131 : Cut := ⟨2131,[(9432317002704587,10611356628042660),(437718460906759741,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11209736173686271),(-17678029156913310,-16318180760227671),(11867254513522958,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]⟩
def f2131 : AnnotatedLeaf := [⟨⟨630587589539840,[9, 6, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33302740342080768,[9, 6, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3061464957936640,[9, 6, 1, 11, 7, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6488286930012416,[9, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨28574514218358272,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t2131 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)
def c3276 : Cut := ⟨3276,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f3276 : AnnotatedLeaf := [⟨⟨30935227873638656,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12269520273660928,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12512673389525504,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨4742717391687936,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨11597455109414912,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t3276 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c3277 : Cut := ⟨3277,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3277 : AnnotatedLeaf := [⟨⟨30935227873638656,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12269520273660928,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12512673389525504,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨4742717391687936,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨11597455109414912,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t3277 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c3278 : Cut := ⟨3278,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3278 : AnnotatedLeaf := [⟨⟨30935227873638656,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12269520273660928,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12512673389525504,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨4742717391687936,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨11597455109414912,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t3278 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c3289 : Cut := ⟨3289,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3289 : AnnotatedLeaf := [⟨⟨30935227873638656,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12269520273660928,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12512673389525504,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨4742717391687936,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨11597455109414912,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t3289 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c3290 : Cut := ⟨3290,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3290 : AnnotatedLeaf := [⟨⟨30935227873638656,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12269520273660928,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12512673389525504,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨4742717391687936,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨11597455109414912,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t3290 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c3292 : Cut := ⟨3292,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f3292 : AnnotatedLeaf := [⟨⟨30935227873638656,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12269520273660928,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12512673389525504,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨4742717391687936,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨11597455109414912,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t3292 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def cuts : List Cut := [c2117,c2131,c3276,c3277,c3278,c3289,c3290,c3292]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2117,t2117,c2117.box),(f2131,t2131,c2131.box),(f3276,t3276,c3276.box),(f3277,t3277,c3277.box),(f3278,t3278,c3278.box),(f3289,t3289,c3289.box),(f3290,t3290,c3290.box),(f3292,t3292,c3292.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2117 : FifthStrict.CornerKernel.rawCheck f2117 t2117 c2117.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2117 : StrictCut c2117 := physical c2117 f2117 t2117 check2117
theorem check2131 : FifthStrict.CornerKernel.rawCheck f2131 t2131 c2131.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2131 : StrictCut c2131 := physical c2131 f2131 t2131 check2131
theorem check3276 : FifthStrict.CornerKernel.rawCheck f3276 t3276 c3276.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3276 : StrictCut c3276 := physical c3276 f3276 t3276 check3276
theorem check3277 : FifthStrict.CornerKernel.rawCheck f3277 t3277 c3277.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3277 : StrictCut c3277 := physical c3277 f3277 t3277 check3277
theorem check3278 : FifthStrict.CornerKernel.rawCheck f3278 t3278 c3278.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3278 : StrictCut c3278 := physical c3278 f3278 t3278 check3278
theorem check3289 : FifthStrict.CornerKernel.rawCheck f3289 t3289 c3289.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3289 : StrictCut c3289 := physical c3289 f3289 t3289 check3289
theorem check3290 : FifthStrict.CornerKernel.rawCheck f3290 t3290 c3290.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3290 : StrictCut c3290 := physical c3290 f3290 t3290 check3290
theorem check3292 : FifthStrict.CornerKernel.rawCheck f3292 t3292 c3292.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3292 : StrictCut c3292 := physical c3292 f3292 t3292 check3292
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2117
  · exact area2131
  · exact area3276
  · exact area3277
  · exact area3278
  · exact area3289
  · exact area3290
  · exact area3292
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0121
