import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0140
def c2099 : Cut := ⟨2099,[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-10878787173485114,-5439393586742557),(3081182000485858,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13443369547338617),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f2099 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 4, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t2099 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)
def c2103 : Cut := ⟨2103,[(0,2358079250676146),(435949901468752631,436834181187756186),(0,7074237752028440),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9497504344732966,10763603109415485),(-5439393586742557,-2719696793371279),(190550542825777,2152720621883097)]⟩
def f2103 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 6, 10, 1, 4, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2103 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (1,1) .done .done))))
def c2108 : Cut := ⟨2108,[(0,4716158501352293),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-10878787173485114,-10538825074313705),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2108 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 4, 8, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t2108 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
def c2155 : Cut := ⟨2155,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-10878787173485114,-5439393586742557),(-8610882487532389,-5990193909233133),(0,5439393586742556),(-4305441243766195,-322630671545418)]⟩
def f2155 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t2155 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done) .done)
def c2177 : Cut := ⟨2177,[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8469506208605915,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,0)]⟩
def f2177 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2177 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done))
def c2185 : Cut := ⟨2185,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(2652839157010665,3537118876014220),(-13598483966856393,-10878787173485114),(-8486090263873744,-4305441243766195),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,0)]⟩
def f2185 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2185 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))
def c2215 : Cut := ⟨2215,[(9432317002704587,11790396253380733),(374934600857507334,382008838609535774),(0,14148475504056880),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,679924198342819),(0,4305441243766194)]⟩
def f2215 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2215 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)
def c2217 : Cut := ⟨2217,[(70152857707615368,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8341792409797002),(0,1359848396685639),(-9956332876209325,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f2217 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2217 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))
def cuts : List Cut := [c2099,c2103,c2108,c2155,c2177,c2185,c2215,c2217]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2099,t2099,c2099.box),(f2103,t2103,c2103.box),(f2108,t2108,c2108.box),(f2155,t2155,c2155.box),(f2177,t2177,c2177.box),(f2185,t2185,c2185.box),(f2215,t2215,c2215.box),(f2217,t2217,c2217.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2099 : FifthStrict.CornerKernel.rawCheck f2099 t2099 c2099.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2099 : StrictCut c2099 := physical c2099 f2099 t2099 check2099
theorem check2103 : FifthStrict.CornerKernel.rawCheck f2103 t2103 c2103.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2103 : StrictCut c2103 := physical c2103 f2103 t2103 check2103
theorem check2108 : FifthStrict.CornerKernel.rawCheck f2108 t2108 c2108.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2108 : StrictCut c2108 := physical c2108 f2108 t2108 check2108
theorem check2155 : FifthStrict.CornerKernel.rawCheck f2155 t2155 c2155.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2155 : StrictCut c2155 := physical c2155 f2155 t2155 check2155
theorem check2177 : FifthStrict.CornerKernel.rawCheck f2177 t2177 c2177.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2177 : StrictCut c2177 := physical c2177 f2177 t2177 check2177
theorem check2185 : FifthStrict.CornerKernel.rawCheck f2185 t2185 c2185.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2185 : StrictCut c2185 := physical c2185 f2185 t2185 check2185
theorem check2215 : FifthStrict.CornerKernel.rawCheck f2215 t2215 c2215.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2215 : StrictCut c2215 := physical c2215 f2215 t2215 check2215
theorem check2217 : FifthStrict.CornerKernel.rawCheck f2217 t2217 c2217.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2217 : StrictCut c2217 := physical c2217 f2217 t2217 check2217
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2099
  · exact area2103
  · exact area2108
  · exact area2155
  · exact area2177
  · exact area2185
  · exact area2215
  · exact area2217
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0140
