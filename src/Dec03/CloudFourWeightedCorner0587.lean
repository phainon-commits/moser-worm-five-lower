import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0587
def c26290 : Cut := ⟨26290,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-15069044353181680,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f26290 : AnnotatedLeaf := [⟨⟨14296414136688175,[2, 1, 11, 6, 12, 9]⟩,.terminal⟩,⟨⟨3581710474223035,[9, 8, 5, 10, 1, 12]⟩,.terminal⟩,⟨⟨19125948992037134,[8, 10, 1, 6, 12, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨12292243057164604,[9, 8, 5, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨22761277377814986,[9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26290 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)
def c26475 : Cut := ⟨26475,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f26475 : AnnotatedLeaf := [⟨⟨15954595146304478,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3843803258755892,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14898586133704655,[0, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10168920504789344,[0, 9, 8, 3, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27191688994373564,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t26475 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c26563 : Cut := ⟨26563,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f26563 : AnnotatedLeaf := [⟨⟨20545933345700587,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18338109919160893,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8844688348212693,[2, 7, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15716554845671777,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8612307579181984,[9, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t26563 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def c26598 : Cut := ⟨26598,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-538180155470775,0)]⟩
def f26598 : AnnotatedLeaf := [⟨⟨15130236902148023,[2, 10, 1, 5, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨7209221346049973,[2, 1, 11, 4, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨3100372598203193,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨15542666684544660,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨31075096506982085,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t26598 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c26652 : Cut := ⟨26652,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f26652 : AnnotatedLeaf := [⟨⟨20890973115812333,[2, 10, 1, 5, 12, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4596569848407705,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨21340643271201658,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13285857843724792,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11943549958781445,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26652 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done))
def c26700 : Cut := ⟨26700,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,0),(0,4305441243766194)]⟩
def f26700 : AnnotatedLeaf := [⟨⟨10746853105508586,[0, 7, 10, 1, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16417595380130067,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16163275523905386,[7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨3327980485044859,[9, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨25401889543339035,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t26700 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c26740 : Cut := ⟨26740,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f26740 : AnnotatedLeaf := [⟨⟨36018163083505657,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2406229755711027,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6707523576235886,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15466561440325205,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11459116182150158,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26740 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c26758 : Cut := ⟨26758,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f26758 : AnnotatedLeaf := [⟨⟨9619961686172001,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24931955567527146,[0, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨679367715558463,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4310635731605200,[0, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32515673337065124,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t26758 : CornerProof.Search := (.branch (0,1) (.branch (2,1) (.branch (0,0) .done .done) .done) .done)
def cuts : List Cut := [c26290,c26475,c26563,c26598,c26652,c26700,c26740,c26758]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26290,t26290,c26290.box),(f26475,t26475,c26475.box),(f26563,t26563,c26563.box),(f26598,t26598,c26598.box),(f26652,t26652,c26652.box),(f26700,t26700,c26700.box),(f26740,t26740,c26740.box),(f26758,t26758,c26758.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26290 : FifthStrict.CornerKernel.rawCheck f26290 t26290 c26290.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26290 : StrictCut c26290 := physical c26290 f26290 t26290 check26290
theorem check26475 : FifthStrict.CornerKernel.rawCheck f26475 t26475 c26475.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26475 : StrictCut c26475 := physical c26475 f26475 t26475 check26475
theorem check26563 : FifthStrict.CornerKernel.rawCheck f26563 t26563 c26563.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26563 : StrictCut c26563 := physical c26563 f26563 t26563 check26563
theorem check26598 : FifthStrict.CornerKernel.rawCheck f26598 t26598 c26598.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26598 : StrictCut c26598 := physical c26598 f26598 t26598 check26598
theorem check26652 : FifthStrict.CornerKernel.rawCheck f26652 t26652 c26652.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26652 : StrictCut c26652 := physical c26652 f26652 t26652 check26652
theorem check26700 : FifthStrict.CornerKernel.rawCheck f26700 t26700 c26700.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26700 : StrictCut c26700 := physical c26700 f26700 t26700 check26700
theorem check26740 : FifthStrict.CornerKernel.rawCheck f26740 t26740 c26740.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26740 : StrictCut c26740 := physical c26740 f26740 t26740 check26740
theorem check26758 : FifthStrict.CornerKernel.rawCheck f26758 t26758 c26758.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26758 : StrictCut c26758 := physical c26758 f26758 t26758 check26758
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26290
  · exact area26475
  · exact area26563
  · exact area26598
  · exact area26652
  · exact area26700
  · exact area26740
  · exact area26758
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0587
