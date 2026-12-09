import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0586
def c25896 : Cut := ⟨25896,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f25896 : AnnotatedLeaf := [⟨⟨22917377951185825,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24421686224952709,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16053667076343298,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1368317507225219,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7296545278220882,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25896 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c26038 : Cut := ⟨26038,[(14148475504056880,18864634005409174),(374934600857507334,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,12916323731298582),(0,1359848396685639),(0,4305441243766194)]⟩
def f26038 : AnnotatedLeaf := [⟨⟨11756406299001781,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14612782369089765,[0, 9, 6, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16026214486055467,[0, 6, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17534897735140055,[0, 9, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12127293148640865,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26038 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done))
def c26058 : Cut := ⟨26058,[(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(0,7074237752028440),(0,1359848396685639),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f26058 : AnnotatedLeaf := [⟨⟨10773802407958385,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3498427600655546,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16823777446833254,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨23056247781789005,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17905338800691744,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t26058 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c26069 : Cut := ⟨26069,[(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26069 : AnnotatedLeaf := [⟨⟨17804460744669574,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9281923885324098,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34605795832231012,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨449183839136346,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9916229736566903,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26069 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def c26072 : Cut := ⟨26072,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26072 : AnnotatedLeaf := [⟨⟨810194834775378,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4761846766585431,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15400821078965550,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40013900607942218,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11070830749659356,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t26072 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c26082 : Cut := ⟨26082,[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26082 : AnnotatedLeaf := [⟨⟨14023063870151427,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6389216720939020,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24475726273107199,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22301599359822193,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4867987813908094,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26082 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c26097 : Cut := ⟨26097,[(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-2152720621883098,0)]⟩
def f26097 : AnnotatedLeaf := [⟨⟨16709779340293858,[0, 9, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8602799787209153,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16613511547580690,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6684701573817311,[0, 6, 2, 7, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨23446801789026921,[0, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26097 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)
def c26139 : Cut := ⟨26139,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-14879799493959870,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f26139 : AnnotatedLeaf := [⟨⟨6356308462832988,[4, 9, 5, 10, 1, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12001540121024858,[5, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨802443311956786,[4, 0, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30462523658468417,[4, 0, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22434778483644885,[4, 0, 9, 2, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t26139 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c25896,c26038,c26058,c26069,c26072,c26082,c26097,c26139]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25896,t25896,c25896.box),(f26038,t26038,c26038.box),(f26058,t26058,c26058.box),(f26069,t26069,c26069.box),(f26072,t26072,c26072.box),(f26082,t26082,c26082.box),(f26097,t26097,c26097.box),(f26139,t26139,c26139.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25896 : FifthStrict.CornerKernel.rawCheck f25896 t25896 c25896.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25896 : StrictCut c25896 := physical c25896 f25896 t25896 check25896
theorem check26038 : FifthStrict.CornerKernel.rawCheck f26038 t26038 c26038.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26038 : StrictCut c26038 := physical c26038 f26038 t26038 check26038
theorem check26058 : FifthStrict.CornerKernel.rawCheck f26058 t26058 c26058.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26058 : StrictCut c26058 := physical c26058 f26058 t26058 check26058
theorem check26069 : FifthStrict.CornerKernel.rawCheck f26069 t26069 c26069.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26069 : StrictCut c26069 := physical c26069 f26069 t26069 check26069
theorem check26072 : FifthStrict.CornerKernel.rawCheck f26072 t26072 c26072.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26072 : StrictCut c26072 := physical c26072 f26072 t26072 check26072
theorem check26082 : FifthStrict.CornerKernel.rawCheck f26082 t26082 c26082.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26082 : StrictCut c26082 := physical c26082 f26082 t26082 check26082
theorem check26097 : FifthStrict.CornerKernel.rawCheck f26097 t26097 c26097.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26097 : StrictCut c26097 := physical c26097 f26097 t26097 check26097
theorem check26139 : FifthStrict.CornerKernel.rawCheck f26139 t26139 c26139.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26139 : StrictCut c26139 := physical c26139 f26139 t26139 check26139
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25896
  · exact area26038
  · exact area26058
  · exact area26069
  · exact area26072
  · exact area26082
  · exact area26097
  · exact area26139
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0586
