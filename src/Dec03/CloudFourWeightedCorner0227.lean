import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0227
def c20172 : Cut := ⟨20172,[(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20172 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20172 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c20191 : Cut := ⟨20191,[(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f20191 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t20191 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c20433 : Cut := ⟨20433,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f20433 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20433 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c26212 : Cut := ⟨26212,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-165686349427049),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26212 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩]
def t26212 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c26974 : Cut := ⟨26974,[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f26974 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26974 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c27002 : Cut := ⟨27002,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f27002 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27002 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c31179 : Cut := ⟨31179,[(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]⟩
def f31179 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩]
def t31179 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c33799 : Cut := ⟨33799,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f33799 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t33799 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c20172,c20191,c20433,c26212,c26974,c27002,c31179,c33799]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20172,t20172,c20172.box),(f20191,t20191,c20191.box),(f20433,t20433,c20433.box),(f26212,t26212,c26212.box),(f26974,t26974,c26974.box),(f27002,t27002,c27002.box),(f31179,t31179,c31179.box),(f33799,t33799,c33799.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20172 : FifthStrict.CornerKernel.rawCheck f20172 t20172 c20172.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20172 : StrictCut c20172 := physical c20172 f20172 t20172 check20172
theorem check20191 : FifthStrict.CornerKernel.rawCheck f20191 t20191 c20191.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20191 : StrictCut c20191 := physical c20191 f20191 t20191 check20191
theorem check20433 : FifthStrict.CornerKernel.rawCheck f20433 t20433 c20433.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20433 : StrictCut c20433 := physical c20433 f20433 t20433 check20433
theorem check26212 : FifthStrict.CornerKernel.rawCheck f26212 t26212 c26212.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26212 : StrictCut c26212 := physical c26212 f26212 t26212 check26212
theorem check26974 : FifthStrict.CornerKernel.rawCheck f26974 t26974 c26974.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26974 : StrictCut c26974 := physical c26974 f26974 t26974 check26974
theorem check27002 : FifthStrict.CornerKernel.rawCheck f27002 t27002 c27002.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27002 : StrictCut c27002 := physical c27002 f27002 t27002 check27002
theorem check31179 : FifthStrict.CornerKernel.rawCheck f31179 t31179 c31179.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31179 : StrictCut c31179 := physical c31179 f31179 t31179 check31179
theorem check33799 : FifthStrict.CornerKernel.rawCheck f33799 t33799 c33799.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33799 : StrictCut c33799 := physical c33799 f33799 t33799 check33799
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20172
  · exact area20191
  · exact area20433
  · exact area26212
  · exact area26974
  · exact area27002
  · exact area31179
  · exact area33799
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0227
