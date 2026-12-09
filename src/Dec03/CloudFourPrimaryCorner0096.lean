import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0096
def c27246 : Cut := ⟨27246,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27246 : AnnotatedLeaf := [⟨⟨72057594037927936,[8, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t27246 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done))
def c27804 : Cut := ⟨27804,[(4716158501352293,7074237752028440),(120262041784483484,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f27804 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩]
def t27804 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c30129 : Cut := ⟨30129,[(9432317002704587,11790396253380733),(438602740625763297,440371300063770407),(7074237752028440,8842797190035550),(-21077650148627408,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f30129 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30129 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))
def c30433 : Cut := ⟨30433,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-8159090380113836,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30433 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩]
def t30433 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (0,0) .done .done)))
def c30473 : Cut := ⟨30473,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f30473 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30473 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done))
def c33293 : Cut := ⟨33293,[(0,4716158501352293),(240524083568966969,254672559073023850),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,16318180760227669),(4305441243766194,12916323731298582),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f33293 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 10, 11, 5, 4, 6]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩]
def t33293 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done))
def c33377 : Cut := ⟨33377,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]⟩
def f33377 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33377 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)
def c251 : Cut := ⟨251,[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-12005540242241146),(-19037877553598949,-17024363916773813),(-15413269244508385,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f251 : AnnotatedLeaf := [⟨⟨59564738536156672,[4, 9, 2, 1]⟩,.terminal⟩,⟨⟨12492855501771264,[4, 9, 2, 1, 11]⟩,.terminal⟩]
def t251 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c27246,c27804,c30129,c30433,c30473,c33293,c33377,c251]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27246,t27246,c27246.box),(f27804,t27804,c27804.box),(f30129,t30129,c30129.box),(f30433,t30433,c30433.box),(f30473,t30473,c30473.box),(f33293,t33293,c33293.box),(f33377,t33377,c33377.box),(f251,t251,c251.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27246 : FifthStrict.CornerKernel.rawCheck f27246 t27246 c27246.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27246 : StrictCut c27246 := physical c27246 f27246 t27246 check27246
theorem check27804 : FifthStrict.CornerKernel.rawCheck f27804 t27804 c27804.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27804 : StrictCut c27804 := physical c27804 f27804 t27804 check27804
theorem check30129 : FifthStrict.CornerKernel.rawCheck f30129 t30129 c30129.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30129 : StrictCut c30129 := physical c30129 f30129 t30129 check30129
theorem check30433 : FifthStrict.CornerKernel.rawCheck f30433 t30433 c30433.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30433 : StrictCut c30433 := physical c30433 f30433 t30433 check30433
theorem check30473 : FifthStrict.CornerKernel.rawCheck f30473 t30473 c30473.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30473 : StrictCut c30473 := physical c30473 f30473 t30473 check30473
theorem check33293 : FifthStrict.CornerKernel.rawCheck f33293 t33293 c33293.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33293 : StrictCut c33293 := physical c33293 f33293 t33293 check33293
theorem check33377 : FifthStrict.CornerKernel.rawCheck f33377 t33377 c33377.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33377 : StrictCut c33377 := physical c33377 f33377 t33377 check33377
theorem check251 : FifthStrict.CornerKernel.rawCheck f251 t251 c251.box = true := check_of_batch batchCheckOK 7 rfl
theorem area251 : StrictCut c251 := physical c251 f251 t251 check251
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27246
  · exact area27804
  · exact area30129
  · exact area30433
  · exact area30473
  · exact area33293
  · exact area33377
  · exact area251
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0096
