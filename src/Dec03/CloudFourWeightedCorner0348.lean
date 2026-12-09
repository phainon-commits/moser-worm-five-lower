import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0348
def c27391 : Cut := ⟨27391,[(66026219018932111,75458536021636699),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f27391 : AnnotatedLeaf := [⟨⟨6665888416877919,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9182672394532679,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29628225311852045,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26580807914665291,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t27391 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c27503 : Cut := ⟨27503,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27503 : AnnotatedLeaf := [⟨⟨11803019419836194,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15239831947921050,[0, 9, 5, 1, 7]⟩,.terminal⟩,⟨⟨15051265871235077,[0, 9, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29963476798935613,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t27503 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c27531 : Cut := ⟨27531,[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27531 : AnnotatedLeaf := [⟨⟨2921294918284574,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1180570940187922,[0, 5, 10, 11, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3772970571759015,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨64182757607696423,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27531 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c27589 : Cut := ⟨27589,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27589 : AnnotatedLeaf := [⟨⟨14188332357425383,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12320335646920921,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36609483408145074,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8939442625436557,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27589 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c27697 : Cut := ⟨27697,[(61310060517579817,66026219018932111),(141484755040568805,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-12138729337333032,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f27697 : AnnotatedLeaf := [⟨⟨7084901812998995,[4, 0, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22704719899419052,[4, 0, 8, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12095032963790085,[4, 0, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30172939361719803,[8, 5, 10, 1, 6, 4, 0, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t27697 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c27704 : Cut := ⟨27704,[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-11770778762593398),(-16915479848150922,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f27704 : AnnotatedLeaf := [⟨⟨862236557709590,[4, 7, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43778604688734597,[8, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11207541432279521,[8, 10, 1, 6, 4, 0, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16209211359204225,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t27704 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done .done) .done)
def c27791 : Cut := ⟨27791,[(0,2358079250676146),(120262041784483484,123799160660497704),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(2152720621883097,6458161865649291)]⟩
def f27791 : AnnotatedLeaf := [⟨⟨19667217031043947,[4, 0, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19452848859529617,[0, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19332012958192461,[4, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13605515189161909,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27791 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c27807 : Cut := ⟨27807,[(4716158501352293,9432317002704587),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def f27807 : AnnotatedLeaf := [⟨⟨1587984360705584,[0, 9, 10, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15560308169462329,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39802477646254632,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15106823861505389,[0, 9, 8, 1, 4, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩]
def t27807 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c27391,c27503,c27531,c27589,c27697,c27704,c27791,c27807]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27391,t27391,c27391.box),(f27503,t27503,c27503.box),(f27531,t27531,c27531.box),(f27589,t27589,c27589.box),(f27697,t27697,c27697.box),(f27704,t27704,c27704.box),(f27791,t27791,c27791.box),(f27807,t27807,c27807.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27391 : FifthStrict.CornerKernel.rawCheck f27391 t27391 c27391.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27391 : StrictCut c27391 := physical c27391 f27391 t27391 check27391
theorem check27503 : FifthStrict.CornerKernel.rawCheck f27503 t27503 c27503.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27503 : StrictCut c27503 := physical c27503 f27503 t27503 check27503
theorem check27531 : FifthStrict.CornerKernel.rawCheck f27531 t27531 c27531.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27531 : StrictCut c27531 := physical c27531 f27531 t27531 check27531
theorem check27589 : FifthStrict.CornerKernel.rawCheck f27589 t27589 c27589.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27589 : StrictCut c27589 := physical c27589 f27589 t27589 check27589
theorem check27697 : FifthStrict.CornerKernel.rawCheck f27697 t27697 c27697.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27697 : StrictCut c27697 := physical c27697 f27697 t27697 check27697
theorem check27704 : FifthStrict.CornerKernel.rawCheck f27704 t27704 c27704.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27704 : StrictCut c27704 := physical c27704 f27704 t27704 check27704
theorem check27791 : FifthStrict.CornerKernel.rawCheck f27791 t27791 c27791.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27791 : StrictCut c27791 := physical c27791 f27791 t27791 check27791
theorem check27807 : FifthStrict.CornerKernel.rawCheck f27807 t27807 c27807.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27807 : StrictCut c27807 := physical c27807 f27807 t27807 check27807
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27391
  · exact area27503
  · exact area27531
  · exact area27589
  · exact area27697
  · exact area27704
  · exact area27791
  · exact area27807
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0348
