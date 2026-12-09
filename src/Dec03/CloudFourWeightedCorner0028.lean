import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0028
def c32106 : Cut := ⟨32106,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,-1513922124401521),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32106 : AnnotatedLeaf := [⟨⟨47997980097730119,[0, 6, 2, 7, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24059613940197816,[10, 0, 6, 2, 12, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t32106 : CornerProof.Search := (.branch (1,3) .done .done)
def c32122 : Cut := ⟨32122,[(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-12507392561677700,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f32122 : AnnotatedLeaf := [⟨⟨48949310178779915,[0, 5, 6, 1, 7, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23108283859148020,[0, 2, 1, 7]⟩,.terminal⟩]
def t32122 : CornerProof.Search := (.branch (0,3) .done .done)
def c32147 : Cut := ⟨32147,[(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f32147 : AnnotatedLeaf := [⟨⟨29448068428447893,[9, 5, 6, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42609525609480042,[2, 1, 7, 4, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t32147 : CornerProof.Search := (.branch (2,1) .done .done)
def c32173 : Cut := ⟨32173,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f32173 : AnnotatedLeaf := [⟨⟨37902110284739733,[0, 9, 2, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨34155483753188202,[0, 2, 5, 10, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32173 : CornerProof.Search := (.branch (0,3) .done .done)
def c32226 : Cut := ⟨32226,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f32226 : AnnotatedLeaf := [⟨⟨42542119116964481,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29515474920963454,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t32226 : CornerProof.Search := (.branch (1,0) .done .done)
def c32263 : Cut := ⟨32263,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-6715269125784142,-738562957003026),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f32263 : AnnotatedLeaf := [⟨⟨41027179611392737,[11, 0, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31030414426535198,[11, 0, 5, 6, 1, 10]⟩,(.rotate 5 .terminal)⟩]
def t32263 : CornerProof.Search := (.branch (1,0) .done .done)
def c32266 : Cut := ⟨32266,[(61310060517579817,66026219018932111),(77816615272312842,99039328528398163),(222838489188895868,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32266 : AnnotatedLeaf := [⟨⟨32644464829250468,[0, 8, 5, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39413129208677467,[0, 2, 1, 7, 10]⟩,.terminal⟩]
def t32266 : CornerProof.Search := (.branch (2,3) .done .done)
def c32574 : Cut := ⟨32574,[(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(4079545190056917,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]⟩
def f32574 : AnnotatedLeaf := [⟨⟨7601382472543594,[12, 0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨64456211565384341,[0, 8, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32574 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c32106,c32122,c32147,c32173,c32226,c32263,c32266,c32574]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32106,t32106,c32106.box),(f32122,t32122,c32122.box),(f32147,t32147,c32147.box),(f32173,t32173,c32173.box),(f32226,t32226,c32226.box),(f32263,t32263,c32263.box),(f32266,t32266,c32266.box),(f32574,t32574,c32574.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32106 : FifthStrict.CornerKernel.rawCheck f32106 t32106 c32106.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32106 : StrictCut c32106 := physical c32106 f32106 t32106 check32106
theorem check32122 : FifthStrict.CornerKernel.rawCheck f32122 t32122 c32122.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32122 : StrictCut c32122 := physical c32122 f32122 t32122 check32122
theorem check32147 : FifthStrict.CornerKernel.rawCheck f32147 t32147 c32147.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32147 : StrictCut c32147 := physical c32147 f32147 t32147 check32147
theorem check32173 : FifthStrict.CornerKernel.rawCheck f32173 t32173 c32173.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32173 : StrictCut c32173 := physical c32173 f32173 t32173 check32173
theorem check32226 : FifthStrict.CornerKernel.rawCheck f32226 t32226 c32226.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32226 : StrictCut c32226 := physical c32226 f32226 t32226 check32226
theorem check32263 : FifthStrict.CornerKernel.rawCheck f32263 t32263 c32263.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32263 : StrictCut c32263 := physical c32263 f32263 t32263 check32263
theorem check32266 : FifthStrict.CornerKernel.rawCheck f32266 t32266 c32266.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32266 : StrictCut c32266 := physical c32266 f32266 t32266 check32266
theorem check32574 : FifthStrict.CornerKernel.rawCheck f32574 t32574 c32574.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32574 : StrictCut c32574 := physical c32574 f32574 t32574 check32574
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32106
  · exact area32122
  · exact area32147
  · exact area32173
  · exact area32226
  · exact area32263
  · exact area32266
  · exact area32574
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0028
