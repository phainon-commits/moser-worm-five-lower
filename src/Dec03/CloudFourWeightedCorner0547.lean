import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0547
def c27518 : Cut := ⟨27518,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15512318172121040,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f27518 : AnnotatedLeaf := [⟨⟨13689685246017563,[4, 8, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6541098138774313,[4, 9, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51174404295193202,[4, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨652406357942855,[5, 10, 1, 4, 8]⟩,.terminal⟩]
def t27518 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)
def c27557 : Cut := ⟨27557,[(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]⟩
def f27557 : AnnotatedLeaf := [⟨⟨28112295734938221,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20817492168119374,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15339842772356517,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7787963362513822,[2, 10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩]
def t27557 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c27579 : Cut := ⟨27579,[(63078619955586927,63668139768255964),(86659412462348393,88427971900355503),(6189958033024885,6411027962775773),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f27579 : AnnotatedLeaf := [⟨⟨17884729644031634,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6576796263494237,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4588302824758922,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43007765305643142,[5, 10, 1, 11, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t27579 : CornerProof.Search := (.branch (0,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done))
def c27658 : Cut := ⟨27658,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(179326131402489,6458161865649291)]⟩
def f27658 : AnnotatedLeaf := [⟨⟨19290093111904939,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨25402541952795454,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3859721790085187,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23505237183142355,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t27658 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def c27682 : Cut := ⟨27682,[(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f27682 : AnnotatedLeaf := [⟨⟨27264878541156234,[0, 9, 8, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19183878849198746,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17469075933232576,[0, 9, 8, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8139760714340378,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t27682 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (1,1) .done .done) .done))
def c27686 : Cut := ⟨27686,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16770181474380964,-9320277971620742),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27686 : AnnotatedLeaf := [⟨⟨31409853719953050,[8, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25568461048251246,[0, 2, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3916473126170360,[8, 5, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨11162806143553278,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t27686 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)
def c27701 : Cut := ⟨27701,[(61310060517579817,66026219018932111),(148558992792597245,169781706048682566),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27701 : AnnotatedLeaf := [⟨⟨175600033214788,[0, 2, 5, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39407977234818943,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18256132137813653,[0, 8, 5, 10, 1, 11, 12, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14217884632080550,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t27701 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)
def c27813 : Cut := ⟨27813,[(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,2152720621883097)]⟩
def f27813 : AnnotatedLeaf := [⟨⟨7098139434443969,[4, 7, 0, 2, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨8675839373462791,[4, 7, 0, 8, 1]⟩,.terminal⟩,⟨⟨4370034603440480,[4, 7, 0, 8, 5, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨51913580626580694,[4, 7, 0, 8, 5, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t27813 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def cuts : List Cut := [c27518,c27557,c27579,c27658,c27682,c27686,c27701,c27813]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27518,t27518,c27518.box),(f27557,t27557,c27557.box),(f27579,t27579,c27579.box),(f27658,t27658,c27658.box),(f27682,t27682,c27682.box),(f27686,t27686,c27686.box),(f27701,t27701,c27701.box),(f27813,t27813,c27813.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27518 : FifthStrict.CornerKernel.rawCheck f27518 t27518 c27518.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27518 : StrictCut c27518 := physical c27518 f27518 t27518 check27518
theorem check27557 : FifthStrict.CornerKernel.rawCheck f27557 t27557 c27557.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27557 : StrictCut c27557 := physical c27557 f27557 t27557 check27557
theorem check27579 : FifthStrict.CornerKernel.rawCheck f27579 t27579 c27579.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27579 : StrictCut c27579 := physical c27579 f27579 t27579 check27579
theorem check27658 : FifthStrict.CornerKernel.rawCheck f27658 t27658 c27658.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27658 : StrictCut c27658 := physical c27658 f27658 t27658 check27658
theorem check27682 : FifthStrict.CornerKernel.rawCheck f27682 t27682 c27682.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27682 : StrictCut c27682 := physical c27682 f27682 t27682 check27682
theorem check27686 : FifthStrict.CornerKernel.rawCheck f27686 t27686 c27686.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27686 : StrictCut c27686 := physical c27686 f27686 t27686 check27686
theorem check27701 : FifthStrict.CornerKernel.rawCheck f27701 t27701 c27701.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27701 : StrictCut c27701 := physical c27701 f27701 t27701 check27701
theorem check27813 : FifthStrict.CornerKernel.rawCheck f27813 t27813 c27813.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27813 : StrictCut c27813 := physical c27813 f27813 t27813 check27813
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27518
  · exact area27557
  · exact area27579
  · exact area27658
  · exact area27682
  · exact area27686
  · exact area27701
  · exact area27813
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0547
