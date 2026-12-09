import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0473
def c2714 : Cut := ⟨2714,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f2714 : AnnotatedLeaf := [⟨⟨14863531411241896,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43331366737095440,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13862695889590599,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2714 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c2767 : Cut := ⟨2767,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f2767 : AnnotatedLeaf := [⟨⟨15263414957297783,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34064479551546724,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22729699529083428,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t2767 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def c2905 : Cut := ⟨2905,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2905 : AnnotatedLeaf := [⟨⟨26463793273012931,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38554357933306159,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7039442831608845,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t2905 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c3128 : Cut := ⟨3128,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3128 : AnnotatedLeaf := [⟨⟨42429687220641537,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5700808161618617,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨23927098655667780,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3128 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c3150 : Cut := ⟨3150,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3150 : AnnotatedLeaf := [⟨⟨32587105936119473,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27822419663218696,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11648068438589765,[0, 9, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3150 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done))
def c3184 : Cut := ⟨3184,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3184 : AnnotatedLeaf := [⟨⟨22220718840099079,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14994288922822971,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34842586275005885,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3184 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done))
def c3492 : Cut := ⟨3492,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3492 : AnnotatedLeaf := [⟨⟨3932371693613735,[9, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10287811633554036,[9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨57837410710760164,[9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3492 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) .done .done)))
def c3570 : Cut := ⟨3570,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3570 : AnnotatedLeaf := [⟨⟨30411781751148295,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨33829848568201778,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7815963718577862,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t3570 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c2714,c2767,c2905,c3128,c3150,c3184,c3492,c3570]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2714,t2714,c2714.box),(f2767,t2767,c2767.box),(f2905,t2905,c2905.box),(f3128,t3128,c3128.box),(f3150,t3150,c3150.box),(f3184,t3184,c3184.box),(f3492,t3492,c3492.box),(f3570,t3570,c3570.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2714 : FifthStrict.CornerKernel.rawCheck f2714 t2714 c2714.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2714 : StrictCut c2714 := physical c2714 f2714 t2714 check2714
theorem check2767 : FifthStrict.CornerKernel.rawCheck f2767 t2767 c2767.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2767 : StrictCut c2767 := physical c2767 f2767 t2767 check2767
theorem check2905 : FifthStrict.CornerKernel.rawCheck f2905 t2905 c2905.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2905 : StrictCut c2905 := physical c2905 f2905 t2905 check2905
theorem check3128 : FifthStrict.CornerKernel.rawCheck f3128 t3128 c3128.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3128 : StrictCut c3128 := physical c3128 f3128 t3128 check3128
theorem check3150 : FifthStrict.CornerKernel.rawCheck f3150 t3150 c3150.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3150 : StrictCut c3150 := physical c3150 f3150 t3150 check3150
theorem check3184 : FifthStrict.CornerKernel.rawCheck f3184 t3184 c3184.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3184 : StrictCut c3184 := physical c3184 f3184 t3184 check3184
theorem check3492 : FifthStrict.CornerKernel.rawCheck f3492 t3492 c3492.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3492 : StrictCut c3492 := physical c3492 f3492 t3492 check3492
theorem check3570 : FifthStrict.CornerKernel.rawCheck f3570 t3570 c3570.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3570 : StrictCut c3570 := physical c3570 f3570 t3570 check3570
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2714
  · exact area2767
  · exact area2905
  · exact area3128
  · exact area3150
  · exact area3184
  · exact area3492
  · exact area3570
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0473
