import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0022
def c26831 : Cut := ⟨26831,[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f26831 : AnnotatedLeaf := [⟨⟨15784435173209177,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨56273158864718758,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26831 : CornerProof.Search := (.branch (0,3) .done .done)
def c27484 : Cut := ⟨27484,[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f27484 : AnnotatedLeaf := [⟨⟨40355735276817091,[2, 10, 1, 6, 7, 8, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31701858761110844,[4, 0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t27484 : CornerProof.Search := (.branch (1,1) .done .done)
def c27623 : Cut := ⟨27623,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27623 : AnnotatedLeaf := [⟨⟨20041075987873937,[0, 5, 3, 7, 10]⟩,.terminal⟩,⟨⟨52016518050053998,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t27623 : CornerProof.Search := (.branch (2,3) .done .done)
def c27674 : Cut := ⟨27674,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27674 : AnnotatedLeaf := [⟨⟨20107781504114698,[4, 7, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨51949812533813237,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t27674 : CornerProof.Search := (.branch (2,0) .done .done)
def c27746 : Cut := ⟨27746,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27746 : AnnotatedLeaf := [⟨⟨1894121769551662,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨70163472268376273,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27746 : CornerProof.Search := (.branch (2,1) .done .done)
def c27943 : Cut := ⟨27943,[(0,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def f27943 : AnnotatedLeaf := [⟨⟨40260161686964885,[0, 9, 2, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31797432350963050,[0, 9, 8, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27943 : CornerProof.Search := (.branch (1,0) .done .done)
def c28188 : Cut := ⟨28188,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28188 : AnnotatedLeaf := [⟨⟨48433078334107530,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨23624515703820405,[0, 7, 1, 3, 5]⟩,.terminal⟩]
def t28188 : CornerProof.Search := (.branch (0,1) .done .done)
def c28322 : Cut := ⟨28322,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f28322 : AnnotatedLeaf := [⟨⟨33324453825384727,[0, 6, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨38733140212543208,[2, 7, 10, 11, 5, 0]⟩,(.rotate 4 .terminal)⟩]
def t28322 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c26831,c27484,c27623,c27674,c27746,c27943,c28188,c28322]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26831,t26831,c26831.box),(f27484,t27484,c27484.box),(f27623,t27623,c27623.box),(f27674,t27674,c27674.box),(f27746,t27746,c27746.box),(f27943,t27943,c27943.box),(f28188,t28188,c28188.box),(f28322,t28322,c28322.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26831 : FifthStrict.CornerKernel.rawCheck f26831 t26831 c26831.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26831 : StrictCut c26831 := physical c26831 f26831 t26831 check26831
theorem check27484 : FifthStrict.CornerKernel.rawCheck f27484 t27484 c27484.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27484 : StrictCut c27484 := physical c27484 f27484 t27484 check27484
theorem check27623 : FifthStrict.CornerKernel.rawCheck f27623 t27623 c27623.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27623 : StrictCut c27623 := physical c27623 f27623 t27623 check27623
theorem check27674 : FifthStrict.CornerKernel.rawCheck f27674 t27674 c27674.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27674 : StrictCut c27674 := physical c27674 f27674 t27674 check27674
theorem check27746 : FifthStrict.CornerKernel.rawCheck f27746 t27746 c27746.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27746 : StrictCut c27746 := physical c27746 f27746 t27746 check27746
theorem check27943 : FifthStrict.CornerKernel.rawCheck f27943 t27943 c27943.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27943 : StrictCut c27943 := physical c27943 f27943 t27943 check27943
theorem check28188 : FifthStrict.CornerKernel.rawCheck f28188 t28188 c28188.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28188 : StrictCut c28188 := physical c28188 f28188 t28188 check28188
theorem check28322 : FifthStrict.CornerKernel.rawCheck f28322 t28322 c28322.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28322 : StrictCut c28322 := physical c28322 f28322 t28322 check28322
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26831
  · exact area27484
  · exact area27623
  · exact area27674
  · exact area27746
  · exact area27943
  · exact area28188
  · exact area28322
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0022
