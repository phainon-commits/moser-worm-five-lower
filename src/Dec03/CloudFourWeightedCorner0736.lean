import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0736
def c11192 : Cut := ⟨11192,[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17141123880425051,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f11192 : AnnotatedLeaf := [⟨⟨31320139997763196,[0, 9, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1984985458884766,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10380631192449923,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11744514490142513,[8, 5, 10, 1, 6, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16627322898687534,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11192 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,1) .done (.branch (2,0) .done .done))) .done)
def c11478 : Cut := ⟨11478,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f11478 : AnnotatedLeaf := [⟨⟨5480645483946005,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨330649024767826,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29772671778460365,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22320290207588799,[6, 2, 7, 10, 1, 3, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14153337543164939,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t11478 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))
def c11492 : Cut := ⟨11492,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-14098504942540471,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-23530407333085)]⟩
def f11492 : AnnotatedLeaf := [⟨⟨33233465443180471,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13924030579135712,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17244632579403268,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1514153932167387,[0, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6141311504041095,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩]
def t11492 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done)))
def c11984 : Cut := ⟨11984,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,7074237752028440),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]⟩
def f11984 : AnnotatedLeaf := [⟨⟨32379470793390573,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9871906307924409,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨8803161403808759,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨10843444869164548,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10159610663639644,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11984 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) .done .done))))
def c12054 : Cut := ⟨12054,[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,10878787173485113),(-12916323731298583,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12054 : AnnotatedLeaf := [⟨⟨4225181906034499,[0, 9, 6, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨576780975674547,[0, 9, 6, 7, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13741003930174431,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19475079059613652,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨34039548166430805,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t12054 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))
def c12116 : Cut := ⟨12116,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f12116 : AnnotatedLeaf := [⟨⟨5359800358995130,[2, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9283582146737351,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4472037901250763,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42013982463022289,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10928191167922400,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t12116 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done))
def c12314 : Cut := ⟨12314,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f12314 : AnnotatedLeaf := [⟨⟨11231030262357358,[0, 6, 2, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4909784677172809,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39807878179004709,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7875364748635633,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8233536170757425,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t12314 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def c12315 : Cut := ⟨12315,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f12315 : AnnotatedLeaf := [⟨⟨19897022028855991,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3948679191819339,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨41407723073973904,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1022196562036080,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5781973181242620,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12315 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)
def cuts : List Cut := [c11192,c11478,c11492,c11984,c12054,c12116,c12314,c12315]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11192,t11192,c11192.box),(f11478,t11478,c11478.box),(f11492,t11492,c11492.box),(f11984,t11984,c11984.box),(f12054,t12054,c12054.box),(f12116,t12116,c12116.box),(f12314,t12314,c12314.box),(f12315,t12315,c12315.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11192 : FifthStrict.CornerKernel.rawCheck f11192 t11192 c11192.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11192 : StrictCut c11192 := physical c11192 f11192 t11192 check11192
theorem check11478 : FifthStrict.CornerKernel.rawCheck f11478 t11478 c11478.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11478 : StrictCut c11478 := physical c11478 f11478 t11478 check11478
theorem check11492 : FifthStrict.CornerKernel.rawCheck f11492 t11492 c11492.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11492 : StrictCut c11492 := physical c11492 f11492 t11492 check11492
theorem check11984 : FifthStrict.CornerKernel.rawCheck f11984 t11984 c11984.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11984 : StrictCut c11984 := physical c11984 f11984 t11984 check11984
theorem check12054 : FifthStrict.CornerKernel.rawCheck f12054 t12054 c12054.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12054 : StrictCut c12054 := physical c12054 f12054 t12054 check12054
theorem check12116 : FifthStrict.CornerKernel.rawCheck f12116 t12116 c12116.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12116 : StrictCut c12116 := physical c12116 f12116 t12116 check12116
theorem check12314 : FifthStrict.CornerKernel.rawCheck f12314 t12314 c12314.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12314 : StrictCut c12314 := physical c12314 f12314 t12314 check12314
theorem check12315 : FifthStrict.CornerKernel.rawCheck f12315 t12315 c12315.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12315 : StrictCut c12315 := physical c12315 f12315 t12315 check12315
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11192
  · exact area11478
  · exact area11492
  · exact area11984
  · exact area12054
  · exact area12116
  · exact area12314
  · exact area12315
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0736
