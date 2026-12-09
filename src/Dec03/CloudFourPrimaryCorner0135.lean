import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0135
def c1050 : Cut := ⟨1050,[(1179039625338073,2358079250676146),(311266461089251372,313035020527258482),(0,3537118876014220),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11295504166141794,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f1050 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 5, 12, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t1050 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (0,1) .done .done))))
def c1066 : Cut := ⟨1066,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10635228902757215),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f1066 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 9]⟩,(.rotate 1 .terminal)⟩]
def t1066 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done)
def c1094 : Cut := ⟨1094,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-5439393586742557,0),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f1094 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t1094 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c1101 : Cut := ⟨1101,[(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f1101 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 3, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t1101 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done)
def c1102 : Cut := ⟨1102,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5118682529502308),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f1102 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1102 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c1105 : Cut := ⟨1105,[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,-269090077735388)]⟩
def f1105 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t1105 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (2,1) (.branch (0,1) .done .done) .done) .done))
def c1110 : Cut := ⟨1110,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-807270233206162)]⟩
def f1110 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1110 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done))
def c1119 : Cut := ⟨1119,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2293208430675083),(-679924198342820,0),(0,1076360310941548)]⟩
def f1119 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t1119 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done)
def cuts : List Cut := [c1050,c1066,c1094,c1101,c1102,c1105,c1110,c1119]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1050,t1050,c1050.box),(f1066,t1066,c1066.box),(f1094,t1094,c1094.box),(f1101,t1101,c1101.box),(f1102,t1102,c1102.box),(f1105,t1105,c1105.box),(f1110,t1110,c1110.box),(f1119,t1119,c1119.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1050 : FifthStrict.CornerKernel.rawCheck f1050 t1050 c1050.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1050 : StrictCut c1050 := physical c1050 f1050 t1050 check1050
theorem check1066 : FifthStrict.CornerKernel.rawCheck f1066 t1066 c1066.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1066 : StrictCut c1066 := physical c1066 f1066 t1066 check1066
theorem check1094 : FifthStrict.CornerKernel.rawCheck f1094 t1094 c1094.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1094 : StrictCut c1094 := physical c1094 f1094 t1094 check1094
theorem check1101 : FifthStrict.CornerKernel.rawCheck f1101 t1101 c1101.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1101 : StrictCut c1101 := physical c1101 f1101 t1101 check1101
theorem check1102 : FifthStrict.CornerKernel.rawCheck f1102 t1102 c1102.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1102 : StrictCut c1102 := physical c1102 f1102 t1102 check1102
theorem check1105 : FifthStrict.CornerKernel.rawCheck f1105 t1105 c1105.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1105 : StrictCut c1105 := physical c1105 f1105 t1105 check1105
theorem check1110 : FifthStrict.CornerKernel.rawCheck f1110 t1110 c1110.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1110 : StrictCut c1110 := physical c1110 f1110 t1110 check1110
theorem check1119 : FifthStrict.CornerKernel.rawCheck f1119 t1119 c1119.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1119 : StrictCut c1119 := physical c1119 f1119 t1119 check1119
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1050
  · exact area1066
  · exact area1094
  · exact area1101
  · exact area1102
  · exact area1105
  · exact area1110
  · exact area1119
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0135
