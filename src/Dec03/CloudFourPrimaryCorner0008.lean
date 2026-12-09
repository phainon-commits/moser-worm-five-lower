import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0008
def c2078 : Cut := ⟨2078,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3795135847973052,-2152720621883098)]⟩
def f2078 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t2078 : CornerProof.Search := (.branch (2,1) .done .done)
def c2080 : Cut := ⟨2080,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-5158970650904854),(-5439393586742557,0),(0,2152720621883097)]⟩
def f2080 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2080 : CornerProof.Search := (.branch (1,0) .done .done)
def c2087 : Cut := ⟨2087,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7109587015334133,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]⟩
def f2087 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 3, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2087 : CornerProof.Search := (.branch (2,1) .done .done)
def c2102 : Cut := ⟨2102,[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-19037877553598949,-18357953355256130),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(12916323731298582,14073668131027478),(-2719696793371279,0),(4305441243766194,6453929923151444)]⟩
def f2102 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 6, 1, 11, 8, 0]⟩,(.rotate 3 .terminal)⟩]
def t2102 : CornerProof.Search := (.branch (2,3) .done .done)
def c2120 : Cut := ⟨2120,[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12276442928754558),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3525936602982698)]⟩
def f2120 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2120 : CornerProof.Search := (.branch (2,1) .done .done)
def c2181 : Cut := ⟨2181,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8193123542065919,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f2181 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t2181 : CornerProof.Search := (.branch (2,3) .done .done)
def c2182 : Cut := ⟨2182,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-16061626181839091,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-297867358778344)]⟩
def f2182 : AnnotatedLeaf := [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t2182 : CornerProof.Search := (.branch (2,3) .done .done)
def c2186 : Cut := ⟨2186,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-11855116411807270,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-1954054952816768)]⟩
def f2186 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t2186 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c2078,c2080,c2087,c2102,c2120,c2181,c2182,c2186]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2078,t2078,c2078.box),(f2080,t2080,c2080.box),(f2087,t2087,c2087.box),(f2102,t2102,c2102.box),(f2120,t2120,c2120.box),(f2181,t2181,c2181.box),(f2182,t2182,c2182.box),(f2186,t2186,c2186.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2078 : FifthStrict.CornerKernel.rawCheck f2078 t2078 c2078.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2078 : StrictCut c2078 := physical c2078 f2078 t2078 check2078
theorem check2080 : FifthStrict.CornerKernel.rawCheck f2080 t2080 c2080.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2080 : StrictCut c2080 := physical c2080 f2080 t2080 check2080
theorem check2087 : FifthStrict.CornerKernel.rawCheck f2087 t2087 c2087.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2087 : StrictCut c2087 := physical c2087 f2087 t2087 check2087
theorem check2102 : FifthStrict.CornerKernel.rawCheck f2102 t2102 c2102.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2102 : StrictCut c2102 := physical c2102 f2102 t2102 check2102
theorem check2120 : FifthStrict.CornerKernel.rawCheck f2120 t2120 c2120.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2120 : StrictCut c2120 := physical c2120 f2120 t2120 check2120
theorem check2181 : FifthStrict.CornerKernel.rawCheck f2181 t2181 c2181.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2181 : StrictCut c2181 := physical c2181 f2181 t2181 check2181
theorem check2182 : FifthStrict.CornerKernel.rawCheck f2182 t2182 c2182.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2182 : StrictCut c2182 := physical c2182 f2182 t2182 check2182
theorem check2186 : FifthStrict.CornerKernel.rawCheck f2186 t2186 c2186.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2186 : StrictCut c2186 := physical c2186 f2186 t2186 check2186
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2078
  · exact area2080
  · exact area2087
  · exact area2102
  · exact area2120
  · exact area2181
  · exact area2182
  · exact area2186
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0008
