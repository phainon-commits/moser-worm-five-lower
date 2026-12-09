import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0181
def c10902 : Cut := ⟨10902,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10902 : AnnotatedLeaf := [⟨⟨58032514182835456,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨14025079855092480,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t10902 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)))
def c10904 : Cut := ⟨10904,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10904 : AnnotatedLeaf := [⟨⟨58032514182835456,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨14025079855092480,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t10904 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)))
def c10906 : Cut := ⟨10906,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f10906 : AnnotatedLeaf := [⟨⟨58032514182835456,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨14025079855092480,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t10906 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)))
def c16407 : Cut := ⟨16407,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f16407 : AnnotatedLeaf := [⟨⟨12289027153000448,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨59768566884927488,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩]
def t16407 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) (.branch (2,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done))
def c18292 : Cut := ⟨18292,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2237615276298881),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f18292 : AnnotatedLeaf := [⟨⟨58560821640881152,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨13496772397046784,[0, 2, 10, 1, 5]⟩,.terminal⟩]
def t18292 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))) .done)
def c18906 : Cut := ⟨18906,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-12916323731298583,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]⟩
def f18906 : AnnotatedLeaf := [⟨⟨65905708680540416,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨6151885357387520,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩]
def t18906 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done))
def c19874 : Cut := ⟨19874,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19874 : AnnotatedLeaf := [⟨⟨9791936133634560,[6, 2, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨62265657904293376,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩]
def t19874 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)) .done)
def c21263 : Cut := ⟨21263,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3800234643327175,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14491004098416945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f21263 : AnnotatedLeaf := [⟨⟨15710944800283648,[6, 4, 12, 2, 10, 1]⟩,.terminal⟩,⟨⟨56346649237644288,[1, 6, 4, 12, 9, 2]⟩,.terminal⟩]
def t21263 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)) .done)
def cuts : List Cut := [c10902,c10904,c10906,c16407,c18292,c18906,c19874,c21263]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10902,t10902,c10902.box),(f10904,t10904,c10904.box),(f10906,t10906,c10906.box),(f16407,t16407,c16407.box),(f18292,t18292,c18292.box),(f18906,t18906,c18906.box),(f19874,t19874,c19874.box),(f21263,t21263,c21263.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10902 : FifthStrict.CornerKernel.rawCheck f10902 t10902 c10902.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10902 : StrictCut c10902 := physical c10902 f10902 t10902 check10902
theorem check10904 : FifthStrict.CornerKernel.rawCheck f10904 t10904 c10904.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10904 : StrictCut c10904 := physical c10904 f10904 t10904 check10904
theorem check10906 : FifthStrict.CornerKernel.rawCheck f10906 t10906 c10906.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10906 : StrictCut c10906 := physical c10906 f10906 t10906 check10906
theorem check16407 : FifthStrict.CornerKernel.rawCheck f16407 t16407 c16407.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16407 : StrictCut c16407 := physical c16407 f16407 t16407 check16407
theorem check18292 : FifthStrict.CornerKernel.rawCheck f18292 t18292 c18292.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18292 : StrictCut c18292 := physical c18292 f18292 t18292 check18292
theorem check18906 : FifthStrict.CornerKernel.rawCheck f18906 t18906 c18906.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18906 : StrictCut c18906 := physical c18906 f18906 t18906 check18906
theorem check19874 : FifthStrict.CornerKernel.rawCheck f19874 t19874 c19874.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19874 : StrictCut c19874 := physical c19874 f19874 t19874 check19874
theorem check21263 : FifthStrict.CornerKernel.rawCheck f21263 t21263 c21263.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21263 : StrictCut c21263 := physical c21263 f21263 t21263 check21263
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10902
  · exact area10904
  · exact area10906
  · exact area16407
  · exact area18292
  · exact area18906
  · exact area19874
  · exact area21263
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0181
