import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0149
def c1156 : Cut := ⟨1156,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f1156 : AnnotatedLeaf := [⟨⟨18166463530533376,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42710026897996544,[7, 1, 8, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11181103609398016,[0, 2, 1, 4, 5]⟩,.terminal⟩]
def t1156 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done))
def c1416 : Cut := ⟨1416,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-13598483966856393,-12918559768513574),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8476337448664696),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1416 : AnnotatedLeaf := [⟨⟨46975864397225472,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13266840604441344,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11814889036261120,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1416 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done)))
def c1529 : Cut := ⟨1529,[(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f1529 : AnnotatedLeaf := [⟨⟨2209840686054656,[7, 1, 5, 0, 6, 2]⟩,(.rotate 2 .terminal)⟩,⟨⟨58058253898071040,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11789499453802240,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t1529 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done)))
def c2160 : Cut := ⟨2160,[(62489100142917890,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f2160 : AnnotatedLeaf := [⟨⟨57592546567932672,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7475672747915776,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6989374722079488,[0, 2, 10, 1, 11, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t2160 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))
def c2189 : Cut := ⟨2189,[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-6619338130265508,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4914436720353682),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f2189 : AnnotatedLeaf := [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t2189 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))
def c2195 : Cut := ⟨2195,[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11924476890100359,-10763603109415486),(-10878787173485114,-8577378588608513),(-14275218986159085,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3255340881819887)]⟩
def f2195 : AnnotatedLeaf := [⟨⟨61543087254371840,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10237841190901760,[2, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨276665592654336,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t2195 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c2247 : Cut := ⟨2247,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,7295307681779328),(2039772595028458,2379734694199868),(-8610882487532389,-8072702332061615),(-1529829446271345,-1359848396685640),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]⟩
def f2247 : AnnotatedLeaf := [⟨⟨35335123074468608,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26008153261476352,[10, 1, 11, 3, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10714317701982976,[2, 1, 11, 3, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2247 : CornerProof.Search := (.branch (0,0) (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done)
def c2275 : Cut := ⟨2275,[(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,13426825123747508),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f2275 : AnnotatedLeaf := [⟨⟨41538909482870528,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2181932807766784,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨28336751747290624,[9, 3, 1, 4, 12]⟩,.terminal⟩]
def t2275 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))
def cuts : List Cut := [c1156,c1416,c1529,c2160,c2189,c2195,c2247,c2275]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1156,t1156,c1156.box),(f1416,t1416,c1416.box),(f1529,t1529,c1529.box),(f2160,t2160,c2160.box),(f2189,t2189,c2189.box),(f2195,t2195,c2195.box),(f2247,t2247,c2247.box),(f2275,t2275,c2275.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1156 : FifthStrict.CornerKernel.rawCheck f1156 t1156 c1156.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1156 : StrictCut c1156 := physical c1156 f1156 t1156 check1156
theorem check1416 : FifthStrict.CornerKernel.rawCheck f1416 t1416 c1416.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1416 : StrictCut c1416 := physical c1416 f1416 t1416 check1416
theorem check1529 : FifthStrict.CornerKernel.rawCheck f1529 t1529 c1529.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1529 : StrictCut c1529 := physical c1529 f1529 t1529 check1529
theorem check2160 : FifthStrict.CornerKernel.rawCheck f2160 t2160 c2160.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2160 : StrictCut c2160 := physical c2160 f2160 t2160 check2160
theorem check2189 : FifthStrict.CornerKernel.rawCheck f2189 t2189 c2189.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2189 : StrictCut c2189 := physical c2189 f2189 t2189 check2189
theorem check2195 : FifthStrict.CornerKernel.rawCheck f2195 t2195 c2195.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2195 : StrictCut c2195 := physical c2195 f2195 t2195 check2195
theorem check2247 : FifthStrict.CornerKernel.rawCheck f2247 t2247 c2247.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2247 : StrictCut c2247 := physical c2247 f2247 t2247 check2247
theorem check2275 : FifthStrict.CornerKernel.rawCheck f2275 t2275 c2275.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2275 : StrictCut c2275 := physical c2275 f2275 t2275 check2275
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1156
  · exact area1416
  · exact area1529
  · exact area2160
  · exact area2189
  · exact area2195
  · exact area2247
  · exact area2275
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0149
