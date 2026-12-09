import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0139
def c2008 : Cut := ⟨2008,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8722284248490965),(-5439393586742557,-4079545190056918),(-2152720621883098,-1206528751691363)]⟩
def f2008 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t2008 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (2,0) .done .done))) .done)
def c2043 : Cut := ⟨2043,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-6134224789923966,-4305441243766195)]⟩
def f2043 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t2043 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))
def c2069 : Cut := ⟨2069,[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-3863947247399572,-2152720621883098)]⟩
def f2069 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2069 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (2,0) (.branch (1,1) .done .done) .done) .done))
def c2072 : Cut := ⟨2072,[(74279496396298625,75458536021636699),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-5919981710178518,-5381801554707744)]⟩
def f2072 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2072 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)
def c2081 : Cut := ⟨2081,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-6683812383106884,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]⟩
def f2081 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2081 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) .done .done))))
def c2084 : Cut := ⟨2084,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(1076360310941548,1614540466412322)]⟩
def f2084 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t2084 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (2,1) .done .done)) .done))
def c2086 : Cut := ⟨2086,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1125089258909697),(-2719696793371279,0),(0,2152720621883097)]⟩
def f2086 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2086 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done)
def c2090 : Cut := ⟨2090,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1941973776600369),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f2090 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2090 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done)
def cuts : List Cut := [c2008,c2043,c2069,c2072,c2081,c2084,c2086,c2090]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2008,t2008,c2008.box),(f2043,t2043,c2043.box),(f2069,t2069,c2069.box),(f2072,t2072,c2072.box),(f2081,t2081,c2081.box),(f2084,t2084,c2084.box),(f2086,t2086,c2086.box),(f2090,t2090,c2090.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2008 : FifthStrict.CornerKernel.rawCheck f2008 t2008 c2008.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2008 : StrictCut c2008 := physical c2008 f2008 t2008 check2008
theorem check2043 : FifthStrict.CornerKernel.rawCheck f2043 t2043 c2043.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2043 : StrictCut c2043 := physical c2043 f2043 t2043 check2043
theorem check2069 : FifthStrict.CornerKernel.rawCheck f2069 t2069 c2069.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2069 : StrictCut c2069 := physical c2069 f2069 t2069 check2069
theorem check2072 : FifthStrict.CornerKernel.rawCheck f2072 t2072 c2072.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2072 : StrictCut c2072 := physical c2072 f2072 t2072 check2072
theorem check2081 : FifthStrict.CornerKernel.rawCheck f2081 t2081 c2081.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2081 : StrictCut c2081 := physical c2081 f2081 t2081 check2081
theorem check2084 : FifthStrict.CornerKernel.rawCheck f2084 t2084 c2084.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2084 : StrictCut c2084 := physical c2084 f2084 t2084 check2084
theorem check2086 : FifthStrict.CornerKernel.rawCheck f2086 t2086 c2086.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2086 : StrictCut c2086 := physical c2086 f2086 t2086 check2086
theorem check2090 : FifthStrict.CornerKernel.rawCheck f2090 t2090 c2090.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2090 : StrictCut c2090 := physical c2090 f2090 t2090 check2090
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2008
  · exact area2043
  · exact area2069
  · exact area2072
  · exact area2081
  · exact area2084
  · exact area2086
  · exact area2090
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0139
