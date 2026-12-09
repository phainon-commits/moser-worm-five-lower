import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0561
def c2458 : Cut := ⟨2458,[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-13598483966856393),(-14341101964963903,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f2458 : AnnotatedLeaf := [⟨⟨12110906603238294,[8, 5, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14076501291509860,[12, 0, 9, 2, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17859229974711086,[4, 9, 8, 10, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17959377348287255,[4, 0, 9, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10051578820181439,[4, 0, 9, 7, 2, 1, 11, 6]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩]
def t2458 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c2485 : Cut := ⟨2485,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,10611356628042660),(-13598483966856393,-12918559768513574),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f2485 : AnnotatedLeaf := [⟨⟨7698272258710224,[9, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨5702370364554989,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3005747208124813,[7, 0, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨48176915556738413,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7474288649799494,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t2485 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done))
def c2506 : Cut := ⟨2506,[(58951981266903670,61310060517579817),(198078657056796327,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-2380610689363388),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f2506 : AnnotatedLeaf := [⟨⟨3712441256018433,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨575469528039837,[0, 7, 2, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19462911649932269,[0, 2, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14794723974983049,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33512047628954346,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2506 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (0,3) .done .done)))
def c2510 : Cut := ⟨2510,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,8610882487532388)]⟩
def f2510 : AnnotatedLeaf := [⟨⟨82407442442377,[9, 2, 3, 1, 4, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21421785958753,[0, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16829898268691173,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨43020329195682001,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨12103537345153629,[0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t2510 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (0,0) .done .done) .done) .done)
def c2519 : Cut := ⟨2519,[(7074237752028440,9432317002704587),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,5381801554707742)]⟩
def f2519 : AnnotatedLeaf := [⟨⟨288837029035917,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56703796375737250,[0, 2, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1481650338278101,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11166323202660675,[0, 9, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2416987092215991,[0, 9, 2, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t2519 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)
def c2536 : Cut := ⟨2536,[(63668139768255964,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f2536 : AnnotatedLeaf := [⟨⟨12536628056961143,[0, 9, 7, 8, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨10489152162856458,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨16007837133444816,[0, 9, 7, 2, 10, 3, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨27082641427069800,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨5941335257595716,[0, 9, 2, 1, 11, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2536 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c2607 : Cut := ⟨2607,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2607 : AnnotatedLeaf := [⟨⟨21377902761247098,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14760109250949595,[9, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨17407681223195280,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8463116365802529,[5, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨10048784436733432,[5, 9, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t2607 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c2675 : Cut := ⟨2675,[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f2675 : AnnotatedLeaf := [⟨⟨35150012180840966,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2845732806006344,[0, 7, 1, 11, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16028006142101632,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12173892230418333,[0, 9, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5859950678560657,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2675 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c2458,c2485,c2506,c2510,c2519,c2536,c2607,c2675]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2458,t2458,c2458.box),(f2485,t2485,c2485.box),(f2506,t2506,c2506.box),(f2510,t2510,c2510.box),(f2519,t2519,c2519.box),(f2536,t2536,c2536.box),(f2607,t2607,c2607.box),(f2675,t2675,c2675.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2458 : FifthStrict.CornerKernel.rawCheck f2458 t2458 c2458.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2458 : StrictCut c2458 := physical c2458 f2458 t2458 check2458
theorem check2485 : FifthStrict.CornerKernel.rawCheck f2485 t2485 c2485.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2485 : StrictCut c2485 := physical c2485 f2485 t2485 check2485
theorem check2506 : FifthStrict.CornerKernel.rawCheck f2506 t2506 c2506.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2506 : StrictCut c2506 := physical c2506 f2506 t2506 check2506
theorem check2510 : FifthStrict.CornerKernel.rawCheck f2510 t2510 c2510.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2510 : StrictCut c2510 := physical c2510 f2510 t2510 check2510
theorem check2519 : FifthStrict.CornerKernel.rawCheck f2519 t2519 c2519.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2519 : StrictCut c2519 := physical c2519 f2519 t2519 check2519
theorem check2536 : FifthStrict.CornerKernel.rawCheck f2536 t2536 c2536.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2536 : StrictCut c2536 := physical c2536 f2536 t2536 check2536
theorem check2607 : FifthStrict.CornerKernel.rawCheck f2607 t2607 c2607.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2607 : StrictCut c2607 := physical c2607 f2607 t2607 check2607
theorem check2675 : FifthStrict.CornerKernel.rawCheck f2675 t2675 c2675.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2675 : StrictCut c2675 := physical c2675 f2675 t2675 check2675
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2458
  · exact area2485
  · exact area2506
  · exact area2510
  · exact area2519
  · exact area2536
  · exact area2607
  · exact area2675
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0561
