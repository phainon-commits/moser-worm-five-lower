import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0563
def c3208 : Cut := ⟨3208,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3208 : AnnotatedLeaf := [⟨⟨2715238227024943,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16723588585006886,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9126403907258750,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16308298693415415,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27184064625221940,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t3208 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c3398 : Cut := ⟨3398,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3398 : AnnotatedLeaf := [⟨⟨22603903543139834,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4411473561047440,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1618166908947469,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11724208732200219,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31699841292592970,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t3398 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c3406 : Cut := ⟨3406,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3406 : AnnotatedLeaf := [⟨⟨22603903543139834,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4411473561047440,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1618166908947469,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11724208732200219,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31699841292592970,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t3406 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c3717 : Cut := ⟨3717,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3717 : AnnotatedLeaf := [⟨⟨6795782966712796,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26752257574578683,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10381176380206414,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12375468869994714,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15752908246435327,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3717 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done))
def c3727 : Cut := ⟨3727,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3727 : AnnotatedLeaf := [⟨⟨3992447915135378,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10478274780806057,[9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨61317697876950,[9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26444820246736161,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31080733397373387,[9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t3727 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))
def c4418 : Cut := ⟨4418,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4418 : AnnotatedLeaf := [⟨⟨728059554593741,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11931909282569309,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14012907308250159,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9341006933153828,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨36043710959360896,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t4418 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c4462 : Cut := ⟨4462,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4462 : AnnotatedLeaf := [⟨⟨4460539234152528,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30638022204128276,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4796612898384069,[6, 2, 7, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨3636638108242413,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28525781593020647,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t4462 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)
def c4770 : Cut := ⟨4770,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f4770 : AnnotatedLeaf := [⟨⟨2189485559282752,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1873288622078604,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14853031899214630,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48043797846841541,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5097990110510406,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4770 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c3208,c3398,c3406,c3717,c3727,c4418,c4462,c4770]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3208,t3208,c3208.box),(f3398,t3398,c3398.box),(f3406,t3406,c3406.box),(f3717,t3717,c3717.box),(f3727,t3727,c3727.box),(f4418,t4418,c4418.box),(f4462,t4462,c4462.box),(f4770,t4770,c4770.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3208 : FifthStrict.CornerKernel.rawCheck f3208 t3208 c3208.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3208 : StrictCut c3208 := physical c3208 f3208 t3208 check3208
theorem check3398 : FifthStrict.CornerKernel.rawCheck f3398 t3398 c3398.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3398 : StrictCut c3398 := physical c3398 f3398 t3398 check3398
theorem check3406 : FifthStrict.CornerKernel.rawCheck f3406 t3406 c3406.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3406 : StrictCut c3406 := physical c3406 f3406 t3406 check3406
theorem check3717 : FifthStrict.CornerKernel.rawCheck f3717 t3717 c3717.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3717 : StrictCut c3717 := physical c3717 f3717 t3717 check3717
theorem check3727 : FifthStrict.CornerKernel.rawCheck f3727 t3727 c3727.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3727 : StrictCut c3727 := physical c3727 f3727 t3727 check3727
theorem check4418 : FifthStrict.CornerKernel.rawCheck f4418 t4418 c4418.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4418 : StrictCut c4418 := physical c4418 f4418 t4418 check4418
theorem check4462 : FifthStrict.CornerKernel.rawCheck f4462 t4462 c4462.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4462 : StrictCut c4462 := physical c4462 f4462 t4462 check4462
theorem check4770 : FifthStrict.CornerKernel.rawCheck f4770 t4770 c4770.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4770 : StrictCut c4770 := physical c4770 f4770 t4770 check4770
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3208
  · exact area3398
  · exact area3406
  · exact area3717
  · exact area3727
  · exact area4418
  · exact area4462
  · exact area4770
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0563
