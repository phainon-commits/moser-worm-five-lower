import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0047
def c20769 : Cut := ⟨20769,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f20769 : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩]
def t20769 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c20770 : Cut := ⟨20770,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20770 : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩]
def t20770 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c20773 : Cut := ⟨20773,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20773 : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩]
def t20773 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c26120 : Cut := ⟨26120,[(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f26120 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 2, 6, 10, 1, 7, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26120 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c27687 : Cut := ⟨27687,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27687 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27687 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c28376 : Cut := ⟨28376,[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-8610882487532389,-4869693998487711),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f28376 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 2, 7, 1]⟩,.terminal⟩]
def t28376 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def c29422 : Cut := ⟨29422,[(61310060517579817,70742377520284405),(208690013684838987,210458573122846097),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]⟩
def f29422 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 11, 1, 3, 6, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 0 4 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t29422 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c29902 : Cut := ⟨29902,[(66026219018932111,70742377520284405),(318340698841279812,339563412097365133),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def f29902 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 9, 3, 1, 5, 10]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t29902 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c20769,c20770,c20773,c26120,c27687,c28376,c29422,c29902]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20769,t20769,c20769.box),(f20770,t20770,c20770.box),(f20773,t20773,c20773.box),(f26120,t26120,c26120.box),(f27687,t27687,c27687.box),(f28376,t28376,c28376.box),(f29422,t29422,c29422.box),(f29902,t29902,c29902.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20769 : FifthStrict.CornerKernel.rawCheck f20769 t20769 c20769.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20769 : StrictCut c20769 := physical c20769 f20769 t20769 check20769
theorem check20770 : FifthStrict.CornerKernel.rawCheck f20770 t20770 c20770.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20770 : StrictCut c20770 := physical c20770 f20770 t20770 check20770
theorem check20773 : FifthStrict.CornerKernel.rawCheck f20773 t20773 c20773.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20773 : StrictCut c20773 := physical c20773 f20773 t20773 check20773
theorem check26120 : FifthStrict.CornerKernel.rawCheck f26120 t26120 c26120.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26120 : StrictCut c26120 := physical c26120 f26120 t26120 check26120
theorem check27687 : FifthStrict.CornerKernel.rawCheck f27687 t27687 c27687.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27687 : StrictCut c27687 := physical c27687 f27687 t27687 check27687
theorem check28376 : FifthStrict.CornerKernel.rawCheck f28376 t28376 c28376.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28376 : StrictCut c28376 := physical c28376 f28376 t28376 check28376
theorem check29422 : FifthStrict.CornerKernel.rawCheck f29422 t29422 c29422.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29422 : StrictCut c29422 := physical c29422 f29422 t29422 check29422
theorem check29902 : FifthStrict.CornerKernel.rawCheck f29902 t29902 c29902.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29902 : StrictCut c29902 := physical c29902 f29902 t29902 check29902
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20769
  · exact area20770
  · exact area20773
  · exact area26120
  · exact area27687
  · exact area28376
  · exact area29422
  · exact area29902
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0047
