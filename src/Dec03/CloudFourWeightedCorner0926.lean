import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0926
def c29095 : Cut := ⟨29095,[(64847179393594037,66026219018932111),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(6459279884256785,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4759469388399736),(-2152720621883098,-1076360310941549)]⟩
def f29095 : AnnotatedLeaf := [⟨⟨41974195676345077,[0, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24704537116999833,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5378861244583025,[0, 9, 2, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t29095 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,1) (.branch (2,1) (.branch (0,0) (.branch (2,0) .done .done) .done) .done) .done) .done))
def c29181 : Cut := ⟨29181,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29181 : AnnotatedLeaf := [⟨⟨43478691485946030,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2699008196130868,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25879894355851036,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t29181 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done) .done)) .done)
def c29182 : Cut := ⟨29182,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29182 : AnnotatedLeaf := [⟨⟨43478691485946030,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2699008196130868,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25879894355851036,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t29182 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done) .done)) .done)
def c29367 : Cut := ⟨29367,[(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,7869061086126967),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29367 : AnnotatedLeaf := [⟨⟨20246901227426280,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15399468774098240,[2, 8, 10, 1, 6, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36411224036403414,[0, 2, 1, 6, 12]⟩,.terminal⟩]
def t29367 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (1,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done)) .done)
def c29488 : Cut := ⟨29488,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-1757964622161354),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29488 : AnnotatedLeaf := [⟨⟨23655583551662640,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨21539515169102123,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26862495317163171,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t29488 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (1,1) (.branch (0,3) .done .done) .done))) .done))
def c29659 : Cut := ⟨29659,[(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(0,2719696793371278),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29659 : AnnotatedLeaf := [⟨⟨23034110942379514,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28393155411853387,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20630327683695033,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t29659 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done)))) .done)
def c29710 : Cut := ⟨29710,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29710 : AnnotatedLeaf := [⟨⟨40788330705511519,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨28190318789204085,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨3078944543212331,[0, 2, 1, 3, 5]⟩,.terminal⟩]
def t29710 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (0,2) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)) .done) .done)
def c30083 : Cut := ⟨30083,[(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,14638902310179792),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f30083 : AnnotatedLeaf := [⟨⟨32290306366240071,[8, 9, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39025858407709196,[4, 2, 6, 1, 11]⟩,.terminal⟩,⟨⟨741429263978667,[8, 2, 1, 11, 7]⟩,.terminal⟩]
def t30083 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done (.branch (0,1) (.branch (2,0) (.branch (1,0) (.branch (2,1) .done .done) .done) .done) .done)) .done)
def cuts : List Cut := [c29095,c29181,c29182,c29367,c29488,c29659,c29710,c30083]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29095,t29095,c29095.box),(f29181,t29181,c29181.box),(f29182,t29182,c29182.box),(f29367,t29367,c29367.box),(f29488,t29488,c29488.box),(f29659,t29659,c29659.box),(f29710,t29710,c29710.box),(f30083,t30083,c30083.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29095 : FifthStrict.CornerKernel.rawCheck f29095 t29095 c29095.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29095 : StrictCut c29095 := physical c29095 f29095 t29095 check29095
theorem check29181 : FifthStrict.CornerKernel.rawCheck f29181 t29181 c29181.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29181 : StrictCut c29181 := physical c29181 f29181 t29181 check29181
theorem check29182 : FifthStrict.CornerKernel.rawCheck f29182 t29182 c29182.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29182 : StrictCut c29182 := physical c29182 f29182 t29182 check29182
theorem check29367 : FifthStrict.CornerKernel.rawCheck f29367 t29367 c29367.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29367 : StrictCut c29367 := physical c29367 f29367 t29367 check29367
theorem check29488 : FifthStrict.CornerKernel.rawCheck f29488 t29488 c29488.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29488 : StrictCut c29488 := physical c29488 f29488 t29488 check29488
theorem check29659 : FifthStrict.CornerKernel.rawCheck f29659 t29659 c29659.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29659 : StrictCut c29659 := physical c29659 f29659 t29659 check29659
theorem check29710 : FifthStrict.CornerKernel.rawCheck f29710 t29710 c29710.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29710 : StrictCut c29710 := physical c29710 f29710 t29710 check29710
theorem check30083 : FifthStrict.CornerKernel.rawCheck f30083 t30083 c30083.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30083 : StrictCut c30083 := physical c30083 f30083 t30083 check30083
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29095
  · exact area29181
  · exact area29182
  · exact area29367
  · exact area29488
  · exact area29659
  · exact area29710
  · exact area30083
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0926
