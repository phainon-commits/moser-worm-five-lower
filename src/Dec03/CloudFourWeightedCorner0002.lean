import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0002
def c20277 : Cut := ⟨20277,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-7474707167779956,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f20277 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t20277 : CornerProof.Search := (.branch (0,1) .done .done)
def c26574 : Cut := ⟨26574,[(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2152720621883098,0)]⟩
def f26574 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 8, 5, 1, 6, 4, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t26574 : CornerProof.Search := (.branch (1,1) .done .done)
def c26575 : Cut := ⟨26575,[(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-15881250171291469,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def f26575 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 8, 5, 1, 6, 4, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t26575 : CornerProof.Search := (.branch (1,1) .done .done)
def c27142 : Cut := ⟨27142,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f27142 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27142 : CornerProof.Search := (.branch (2,3) .done .done)
def c27617 : Cut := ⟨27617,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27617 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t27617 : CornerProof.Search := (.branch (2,3) .done .done)
def c28050 : Cut := ⟨28050,[(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]⟩
def f28050 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28050 : CornerProof.Search := (.branch (2,3) .done .done)
def c29708 : Cut := ⟨29708,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29708 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t29708 : CornerProof.Search := (.branch (0,0) .done .done)
def c30438 : Cut := ⟨30438,[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f30438 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t30438 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c20277,c26574,c26575,c27142,c27617,c28050,c29708,c30438]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20277,t20277,c20277.box),(f26574,t26574,c26574.box),(f26575,t26575,c26575.box),(f27142,t27142,c27142.box),(f27617,t27617,c27617.box),(f28050,t28050,c28050.box),(f29708,t29708,c29708.box),(f30438,t30438,c30438.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20277 : FifthStrict.CornerKernel.rawCheck f20277 t20277 c20277.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20277 : StrictCut c20277 := physical c20277 f20277 t20277 check20277
theorem check26574 : FifthStrict.CornerKernel.rawCheck f26574 t26574 c26574.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26574 : StrictCut c26574 := physical c26574 f26574 t26574 check26574
theorem check26575 : FifthStrict.CornerKernel.rawCheck f26575 t26575 c26575.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26575 : StrictCut c26575 := physical c26575 f26575 t26575 check26575
theorem check27142 : FifthStrict.CornerKernel.rawCheck f27142 t27142 c27142.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27142 : StrictCut c27142 := physical c27142 f27142 t27142 check27142
theorem check27617 : FifthStrict.CornerKernel.rawCheck f27617 t27617 c27617.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27617 : StrictCut c27617 := physical c27617 f27617 t27617 check27617
theorem check28050 : FifthStrict.CornerKernel.rawCheck f28050 t28050 c28050.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28050 : StrictCut c28050 := physical c28050 f28050 t28050 check28050
theorem check29708 : FifthStrict.CornerKernel.rawCheck f29708 t29708 c29708.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29708 : StrictCut c29708 := physical c29708 f29708 t29708 check29708
theorem check30438 : FifthStrict.CornerKernel.rawCheck f30438 t30438 c30438.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30438 : StrictCut c30438 := physical c30438 f30438 t30438 check30438
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20277
  · exact area26574
  · exact area26575
  · exact area27142
  · exact area27617
  · exact area28050
  · exact area29708
  · exact area30438
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0002
