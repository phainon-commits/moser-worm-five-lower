import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0040
def c1043 : Cut := ⟨1043,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12492813869251946),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f1043 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩]
def t1043 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c1049 : Cut := ⟨1049,[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10149492264227245),(-21757574346970227,-19037877553598949),(14082706315047654,15706592651406697),(-8159090380113836,-5439393586742557),(874234436209518,2152720621883097)]⟩
def f1049 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t1049 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c1067 : Cut := ⟨1067,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10084415609899712),(-13598483966856393,-12238635570170754),(10865973171537348,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f1067 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩]
def t1067 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c1087 : Cut := ⟨1087,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12320154506449846),(-13598483966856393,-10878787173485114),(10053420035824296,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f1087 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t1087 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c1117 : Cut := ⟨1117,[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-5862373104897074),(-5439393586742557,0),(0,2152720621883097)]⟩
def f1117 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t1117 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c1171 : Cut := ⟨1171,[(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16948004484371822),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-6371029822938629,0)]⟩
def f1171 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t1171 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c1174 : Cut := ⟨1174,[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(11181443479963218,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17200678040745518,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f1174 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1174 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c1180 : Cut := ⟨1180,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8471469778043448,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f1180 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1180 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def cuts : List Cut := [c1043,c1049,c1067,c1087,c1117,c1171,c1174,c1180]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1043,t1043,c1043.box),(f1049,t1049,c1049.box),(f1067,t1067,c1067.box),(f1087,t1087,c1087.box),(f1117,t1117,c1117.box),(f1171,t1171,c1171.box),(f1174,t1174,c1174.box),(f1180,t1180,c1180.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1043 : FifthStrict.CornerKernel.rawCheck f1043 t1043 c1043.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1043 : StrictCut c1043 := physical c1043 f1043 t1043 check1043
theorem check1049 : FifthStrict.CornerKernel.rawCheck f1049 t1049 c1049.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1049 : StrictCut c1049 := physical c1049 f1049 t1049 check1049
theorem check1067 : FifthStrict.CornerKernel.rawCheck f1067 t1067 c1067.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1067 : StrictCut c1067 := physical c1067 f1067 t1067 check1067
theorem check1087 : FifthStrict.CornerKernel.rawCheck f1087 t1087 c1087.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1087 : StrictCut c1087 := physical c1087 f1087 t1087 check1087
theorem check1117 : FifthStrict.CornerKernel.rawCheck f1117 t1117 c1117.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1117 : StrictCut c1117 := physical c1117 f1117 t1117 check1117
theorem check1171 : FifthStrict.CornerKernel.rawCheck f1171 t1171 c1171.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1171 : StrictCut c1171 := physical c1171 f1171 t1171 check1171
theorem check1174 : FifthStrict.CornerKernel.rawCheck f1174 t1174 c1174.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1174 : StrictCut c1174 := physical c1174 f1174 t1174 check1174
theorem check1180 : FifthStrict.CornerKernel.rawCheck f1180 t1180 c1180.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1180 : StrictCut c1180 := physical c1180 f1180 t1180 check1180
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1043
  · exact area1049
  · exact area1067
  · exact area1087
  · exact area1117
  · exact area1171
  · exact area1174
  · exact area1180
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0040
