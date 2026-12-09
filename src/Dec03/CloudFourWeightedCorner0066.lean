import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0066
def c27768 : Cut := ⟨27768,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27768 : AnnotatedLeaf := [⟨⟨34461405926000888,[0, 2, 8, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨5650760199391604,[0, 2, 8, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨31945427912535442,[4, 7, 0, 2, 5, 1, 6]⟩,(.rotate 6 .terminal)⟩]
def t27768 : CornerProof.Search := (.branch (0,0) .done .done)
def c27805 : Cut := ⟨27805,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27805 : AnnotatedLeaf := [⟨⟨38824864092201208,[0, 2, 8, 5, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21933496355448672,[0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨11299233590278055,[0, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27805 : CornerProof.Search := (.branch (0,3) .done .done)
def c27926 : Cut := ⟨27926,[(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,10611356628042660),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f27926 : AnnotatedLeaf := [⟨⟨872873555615644,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47955580568809087,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23229139913503203,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t27926 : CornerProof.Search := (.branch (0,3) .done .done)
def c27937 : Cut := ⟨27937,[(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(4305441243766194,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f27937 : AnnotatedLeaf := [⟨⟨13355801556184024,[0, 2, 12, 3, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5727081153038380,[0, 8, 12, 9, 4, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨52974711328705531,[0, 8, 12, 9, 6, 4, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t27937 : CornerProof.Search := (.branch (1,3) .done .done)
def c27984 : Cut := ⟨27984,[(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,0),(0,2152720621883097)]⟩
def f27984 : AnnotatedLeaf := [⟨⟨18985087420645734,[8, 5, 1, 6, 4, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15599046676706042,[4, 0, 8, 5, 1, 9, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37473459940576158,[4, 0, 8, 5, 12, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27984 : CornerProof.Search := (.branch (0,1) .done .done)
def c28071 : Cut := ⟨28071,[(11790396253380733,14148475504056880),(311266461089251372,321877817717294032),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f28071 : AnnotatedLeaf := [⟨⟨14520185838735236,[5, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20993546524464571,[9, 7, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36543861674728127,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28071 : CornerProof.Search := (.branch (1,0) .done .done)
def c28082 : Cut := ⟨28082,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]⟩
def f28082 : AnnotatedLeaf := [⟨⟨19461535782231709,[0, 6, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34007289672944235,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18588768582751991,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28082 : CornerProof.Search := (.branch (2,0) .done .done)
def c28100 : Cut := ⟨28100,[(0,4716158501352293),(311266461089251372,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,0),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28100 : AnnotatedLeaf := [⟨⟨5884079230121901,[0, 9, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18183503127055005,[2, 7, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47990011680751029,[0, 9, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t28100 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c27768,c27805,c27926,c27937,c27984,c28071,c28082,c28100]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27768,t27768,c27768.box),(f27805,t27805,c27805.box),(f27926,t27926,c27926.box),(f27937,t27937,c27937.box),(f27984,t27984,c27984.box),(f28071,t28071,c28071.box),(f28082,t28082,c28082.box),(f28100,t28100,c28100.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27768 : FifthStrict.CornerKernel.rawCheck f27768 t27768 c27768.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27768 : StrictCut c27768 := physical c27768 f27768 t27768 check27768
theorem check27805 : FifthStrict.CornerKernel.rawCheck f27805 t27805 c27805.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27805 : StrictCut c27805 := physical c27805 f27805 t27805 check27805
theorem check27926 : FifthStrict.CornerKernel.rawCheck f27926 t27926 c27926.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27926 : StrictCut c27926 := physical c27926 f27926 t27926 check27926
theorem check27937 : FifthStrict.CornerKernel.rawCheck f27937 t27937 c27937.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27937 : StrictCut c27937 := physical c27937 f27937 t27937 check27937
theorem check27984 : FifthStrict.CornerKernel.rawCheck f27984 t27984 c27984.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27984 : StrictCut c27984 := physical c27984 f27984 t27984 check27984
theorem check28071 : FifthStrict.CornerKernel.rawCheck f28071 t28071 c28071.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28071 : StrictCut c28071 := physical c28071 f28071 t28071 check28071
theorem check28082 : FifthStrict.CornerKernel.rawCheck f28082 t28082 c28082.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28082 : StrictCut c28082 := physical c28082 f28082 t28082 check28082
theorem check28100 : FifthStrict.CornerKernel.rawCheck f28100 t28100 c28100.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28100 : StrictCut c28100 := physical c28100 f28100 t28100 check28100
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27768
  · exact area27805
  · exact area27926
  · exact area27937
  · exact area27984
  · exact area28071
  · exact area28082
  · exact area28100
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0066
