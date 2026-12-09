import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0806
def c32045 : Cut := ⟨32045,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32045 : AnnotatedLeaf := [⟨⟨28944854436656805,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43112739601271130,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32045 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,1) .done .done))) .done) .done)
def c32092 : Cut := ⟨32092,[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f32092 : AnnotatedLeaf := [⟨⟨6871043881093680,[5, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨65186550156834255,[5, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t32092 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done))) .done)
def c32660 : Cut := ⟨32660,[(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]⟩
def f32660 : AnnotatedLeaf := [⟨⟨26869182333947485,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45188411703980450,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32660 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done))
def c33345 : Cut := ⟨33345,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]⟩
def f33345 : AnnotatedLeaf := [⟨⟨44237580765884555,[10, 0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27820013272043380,[0, 2, 7, 1, 3, 8, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33345 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done))
def c33746 : Cut := ⟨33746,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33746 : AnnotatedLeaf := [⟨⟨52007895206005855,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20049698831922080,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t33746 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done))
def c34027 : Cut := ⟨34027,[(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,0)]⟩
def f34027 : AnnotatedLeaf := [⟨⟨39890739191751839,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32166854846176096,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t34027 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done (.branch (1,0) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)))
def c34055 : Cut := ⟨34055,[(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f34055 : AnnotatedLeaf := [⟨⟨39633382324111242,[2, 3, 1, 11, 7, 8, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨32424211713816693,[2, 6, 10, 1, 8, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t34055 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) (.branch (2,3) .done .done) .done))) .done)
def c34118 : Cut := ⟨34118,[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f34118 : AnnotatedLeaf := [⟨⟨39094705907990329,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32962888129937606,[0, 9, 5, 6, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t34118 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)))
def cuts : List Cut := [c32045,c32092,c32660,c33345,c33746,c34027,c34055,c34118]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32045,t32045,c32045.box),(f32092,t32092,c32092.box),(f32660,t32660,c32660.box),(f33345,t33345,c33345.box),(f33746,t33746,c33746.box),(f34027,t34027,c34027.box),(f34055,t34055,c34055.box),(f34118,t34118,c34118.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32045 : FifthStrict.CornerKernel.rawCheck f32045 t32045 c32045.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32045 : StrictCut c32045 := physical c32045 f32045 t32045 check32045
theorem check32092 : FifthStrict.CornerKernel.rawCheck f32092 t32092 c32092.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32092 : StrictCut c32092 := physical c32092 f32092 t32092 check32092
theorem check32660 : FifthStrict.CornerKernel.rawCheck f32660 t32660 c32660.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32660 : StrictCut c32660 := physical c32660 f32660 t32660 check32660
theorem check33345 : FifthStrict.CornerKernel.rawCheck f33345 t33345 c33345.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33345 : StrictCut c33345 := physical c33345 f33345 t33345 check33345
theorem check33746 : FifthStrict.CornerKernel.rawCheck f33746 t33746 c33746.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33746 : StrictCut c33746 := physical c33746 f33746 t33746 check33746
theorem check34027 : FifthStrict.CornerKernel.rawCheck f34027 t34027 c34027.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34027 : StrictCut c34027 := physical c34027 f34027 t34027 check34027
theorem check34055 : FifthStrict.CornerKernel.rawCheck f34055 t34055 c34055.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34055 : StrictCut c34055 := physical c34055 f34055 t34055 check34055
theorem check34118 : FifthStrict.CornerKernel.rawCheck f34118 t34118 c34118.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34118 : StrictCut c34118 := physical c34118 f34118 t34118 check34118
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32045
  · exact area32092
  · exact area32660
  · exact area33345
  · exact area33746
  · exact area34027
  · exact area34055
  · exact area34118
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0806
