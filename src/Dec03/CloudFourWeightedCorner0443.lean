import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0443
def c10709 : Cut := ⟨10709,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f10709 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10709 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (0,1) .done .done) .done))
def c12998 : Cut := ⟨12998,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12998 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12998 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done))
def c12999 : Cut := ⟨12999,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12999 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12999 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done))
def c16025 : Cut := ⟨16025,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16025 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t16025 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def c16297 : Cut := ⟨16297,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f16297 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16297 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (1,1) .done .done) .done) .done)
def c16304 : Cut := ⟨16304,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f16304 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16304 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))
def c16947 : Cut := ⟨16947,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f16947 : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 0, 9, 2, 5, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t16947 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)
def c17843 : Cut := ⟨17843,[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f17843 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t17843 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c10709,c12998,c12999,c16025,c16297,c16304,c16947,c17843]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10709,t10709,c10709.box),(f12998,t12998,c12998.box),(f12999,t12999,c12999.box),(f16025,t16025,c16025.box),(f16297,t16297,c16297.box),(f16304,t16304,c16304.box),(f16947,t16947,c16947.box),(f17843,t17843,c17843.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10709 : FifthStrict.CornerKernel.rawCheck f10709 t10709 c10709.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10709 : StrictCut c10709 := physical c10709 f10709 t10709 check10709
theorem check12998 : FifthStrict.CornerKernel.rawCheck f12998 t12998 c12998.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12998 : StrictCut c12998 := physical c12998 f12998 t12998 check12998
theorem check12999 : FifthStrict.CornerKernel.rawCheck f12999 t12999 c12999.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12999 : StrictCut c12999 := physical c12999 f12999 t12999 check12999
theorem check16025 : FifthStrict.CornerKernel.rawCheck f16025 t16025 c16025.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16025 : StrictCut c16025 := physical c16025 f16025 t16025 check16025
theorem check16297 : FifthStrict.CornerKernel.rawCheck f16297 t16297 c16297.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16297 : StrictCut c16297 := physical c16297 f16297 t16297 check16297
theorem check16304 : FifthStrict.CornerKernel.rawCheck f16304 t16304 c16304.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16304 : StrictCut c16304 := physical c16304 f16304 t16304 check16304
theorem check16947 : FifthStrict.CornerKernel.rawCheck f16947 t16947 c16947.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16947 : StrictCut c16947 := physical c16947 f16947 t16947 check16947
theorem check17843 : FifthStrict.CornerKernel.rawCheck f17843 t17843 c17843.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17843 : StrictCut c17843 := physical c17843 f17843 t17843 check17843
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10709
  · exact area12998
  · exact area12999
  · exact area16025
  · exact area16297
  · exact area16304
  · exact area16947
  · exact area17843
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0443
