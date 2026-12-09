import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0082
def c1021 : Cut := ⟨1021,[(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f1021 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t1021 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)
def c1033 : Cut := ⟨1033,[(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14278408165199213,-13598483966856393),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f1033 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 4, 5, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t1033 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))
def c1035 : Cut := ⟨1035,[(0,4716158501352293),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,14449552967446627),(-5439393586742557,-2719696793371279),(369788043387600,2152720621883097)]⟩
def f1035 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t1035 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c1046 : Cut := ⟨1046,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5406324195110730,8610882487532388),(-10878787173485114,-5439393586742557),(14530864197710904,15069044353181679),(-10878787173485114,-5439393586742557),(100380551950475,4305441243766194)]⟩
def f1046 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t1046 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) .done .done)))
def c1077 : Cut := ⟨1077,[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15419768839490606),(-4079545190056918,-2719696793371279),(105464935785792,2152720621883097)]⟩
def f1077 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 9, 1, 11, 8, 5, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩]
def t1077 : CornerProof.Search := (.branch (1,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)
def c1093 : Cut := ⟨1093,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,884279719003555),(-24477271140341506,-21757574346970227),(583198137345969,2152720621883097),(-19037877553598949,-16318180760227671),(0,1925397647667885),(-5439393586742557,-4079545190056918),(31615989960081,2152720621883097)]⟩
def f1093 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 0, 2, 10, 1, 8, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t1093 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)
def c1097 : Cut := ⟨1097,[(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(0,339962099171409),(-2152720621883098,0)]⟩
def f1097 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t1097 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))
def c1099 : Cut := ⟨1099,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(4421398595017775,5305678314021330),(-1359848396685640,0),(-3767261088295421,-3498171010560034),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]⟩
def f1099 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t1099 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (2,1) .done .done) .done))
def cuts : List Cut := [c1021,c1033,c1035,c1046,c1077,c1093,c1097,c1099]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1021,t1021,c1021.box),(f1033,t1033,c1033.box),(f1035,t1035,c1035.box),(f1046,t1046,c1046.box),(f1077,t1077,c1077.box),(f1093,t1093,c1093.box),(f1097,t1097,c1097.box),(f1099,t1099,c1099.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1021 : FifthStrict.CornerKernel.rawCheck f1021 t1021 c1021.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1021 : StrictCut c1021 := physical c1021 f1021 t1021 check1021
theorem check1033 : FifthStrict.CornerKernel.rawCheck f1033 t1033 c1033.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1033 : StrictCut c1033 := physical c1033 f1033 t1033 check1033
theorem check1035 : FifthStrict.CornerKernel.rawCheck f1035 t1035 c1035.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1035 : StrictCut c1035 := physical c1035 f1035 t1035 check1035
theorem check1046 : FifthStrict.CornerKernel.rawCheck f1046 t1046 c1046.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1046 : StrictCut c1046 := physical c1046 f1046 t1046 check1046
theorem check1077 : FifthStrict.CornerKernel.rawCheck f1077 t1077 c1077.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1077 : StrictCut c1077 := physical c1077 f1077 t1077 check1077
theorem check1093 : FifthStrict.CornerKernel.rawCheck f1093 t1093 c1093.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1093 : StrictCut c1093 := physical c1093 f1093 t1093 check1093
theorem check1097 : FifthStrict.CornerKernel.rawCheck f1097 t1097 c1097.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1097 : StrictCut c1097 := physical c1097 f1097 t1097 check1097
theorem check1099 : FifthStrict.CornerKernel.rawCheck f1099 t1099 c1099.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1099 : StrictCut c1099 := physical c1099 f1099 t1099 check1099
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1021
  · exact area1033
  · exact area1035
  · exact area1046
  · exact area1077
  · exact area1093
  · exact area1097
  · exact area1099
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0082
